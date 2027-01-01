import TargetBareSeeds.Margin
import TargetReconstruction.Bounds.DiagonalBaire

/-! One-slot uniform boundedness uses only the fixed outside labels and tests. No bound for a word with a new differentiated label enters the proof. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetReconstruction.Bounds.Diagonal (linear fits_update)
open TargetReconstruction.CutoffProof
open scoped Uniformity
variable {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℕ} {K : Fin k → Set Space}
  {T : ℕ → Word V → ℂ} {v : Fin k → V} {g : Fin k → Test} {d : ℝ}
def bounded (x : ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ᶠ n in atTop, ‖x n‖ ≤ C

def close (x y : ℕ → ℂ) : Prop :=
  Tendsto (fun n => x n - y n) atTop (𝓝 0)

def slot (U : Word V → ℂ) (v : Fin k → V) (g : Fin k → Test) (i : Fin k)
    (h : Multi U K) (hg : Fits K g) (hK : IsClosed (K i)) :
    supported (K i) →L[ℂ] ℂ where
  toLinearMap := linear (fun f : supported (K i) => U (word v (Function.update g i f.val)))
    (fun z x y => h.test v g hg i z x y ((mem_supported hK x).mp x.property)
      ((mem_supported hK y).mp y.property))
  cont := (h.continuous v g hg i).comp
    (continuous_subtype_val.subtype_mk fun x => (mem_supported hK _).mp x.property)

theorem one_position (hM : ∀ n, Multi (T n) K) (hg : Fits K g) (i : Fin k)
    (hK : IsClosed (K i))
    (b : ∀ f : Test, tsupport f ⊆ K i →
      bounded (fun n => T n (word v (Function.update g i f)))) :
    Equicontinuous (fun (n : ℕ) (f : supported (K i)) => T n (word v (Function.update g i f.val))) := by
  let H := supported (K i)
  letI := XuGap.NativeSchwartz.test_complete Space
  letI : CompleteSpace H := (closed_supported (K i)).completeSpace_coe
  letI : IsUniformAddGroup H := inferInstanceAs (IsUniformAddGroup H.toAddSubgroup)
  letI : (𝓤 Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  letI : (𝓤 H).IsCountablyGenerated :=
    inferInstanceAs (𝓤 ↥(H : Set Test)).IsCountablyGenerated
  let T' : ℕ → H →L[ℂ] ℂ := fun n => slot (T n) v g i (hM n) hg hK
  change Equicontinuous (fun n x => T' n x)
  apply UniformEquicontinuous.equicontinuous
  refine (norm_withSeminorms ℂ ℂ).banach_steinhaus (𝓕 := T') ?_
  intro _ x
  apply IsBoundedUnder.bddAbove_range (f := fun n => ‖T' n x‖)
  exact b x.val ((mem_supported hK x).mp x.property)

theorem moving (hM : ∀ n, Multi (T n) K) (hg : Fits K g) (i : Fin k)
    (hK : IsClosed (K i))
    (b : ∀ f : Test, tsupport f ⊆ K i →
      bounded (fun n => T n (word v (Function.update g i f))))
    {f : ℕ → Test} {t : Test} (hs : tsupport t ⊆ K i)
    (hf : ∀ᶠ n in atTop, tsupport (f n) ⊆ K i) (ht : Tendsto f atTop (𝓝 t)) :
    close (fun n => T n (word v (Function.update g i (f n))))
      (fun n => T n (word v (Function.update g i t))) := by
  have h := one_position hM hg i hK b
  let t' : supported (K i) := ⟨t, (mem_supported hK _).mpr hs⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have nh := Metric.equicontinuousAt_iff_right.mp (h t') ε hε
  rw [nhds_subtype_eq_comap, eventually_comap] at nh
  filter_upwards [hf, ht.eventually nh] with n hfn hnear
  let f' : supported (K i) := ⟨f n, (mem_supported hK _).mpr hfn⟩
  rw [dist_zero_right, ← dist_eq_norm, dist_comm]
  exact hnear f' rfl n

end
end TargetBareSeeds

#print axioms TargetBareSeeds.bounded
#print axioms TargetBareSeeds.close
#print axioms TargetBareSeeds.slot
#print axioms TargetBareSeeds.one_position
#print axioms TargetBareSeeds.moving
