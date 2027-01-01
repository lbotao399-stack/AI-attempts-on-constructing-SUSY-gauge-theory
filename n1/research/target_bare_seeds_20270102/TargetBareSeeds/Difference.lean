import TargetBareSeeds.Uniform
import TargetProductBridge.BareDerivative

/-! Moving the test costs no extra order of bounded words at any fixed torus. -/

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
open TargetProductBridge

def lower (i : Fin 4) (f : Test) : Test :=
  -partialDeriv (EuclideanSpace.single i 1) f

theorem lower_sub (i : Fin 4) (f : Test) :
    tsupport (lower i f) ⊆ tsupport f := by
  unfold lower
  exact (tsupport_neg _).subset.trans (tsupport_partialDeriv_subset _ _)

theorem small_support {r : ℝ} (hr : 0 < r) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (e : Space) (f : Test) :
    ∀ᶠ n in atTop, tsupport (centralDiffQuot e (a n) f) ⊆ thick (tsupport f) r := by
  have hw : Tendsto (fun n => ‖a n • e‖) atTop (𝓝 0) := by
    simpa using (ha.smul (tendsto_const_nhds (x := e))).norm
  filter_upwards [hw.eventually (gt_mem_nhds hr)] with n hn
  refine tsupport_centralDiffQuot_subset _ _ _ (fun y hy => thick_add hy hn.le) ?_
  intro y hy
  rw [sub_eq_add_neg]
  exact thick_add hy (by simpa only [norm_neg] using hn.le)

theorem quotient (hM : ∀ n k (K : Fin k → Set Space), Multi (T n) K)
    (h : Separate d (word v g)) (i : Fin k)
    (b : ∀ f : Test, Separate d (word v (Function.update g i f)) →
      bounded (fun n => T n (word v (Function.update g i f))))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha' : ∀ n, 0 < a n) (μ : Fin 4) :
    close (fun n => T n (word v (Function.update g i
      (centralDiffQuot (EuclideanSpace.single μ 1) (a n) (g i)))))
      (fun n => T n (word v (Function.update g i (lower μ (g i))))) := by
  obtain ⟨r,hr,hK⟩ := thick_room (torus_word h)
  have hg : Fits (fun j => thick (tsupport (g j)) r) g := fun _ => thick_sub hr.le
  have hn : Tendsto a atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha
      (Eventually.of_forall fun n => (ha' n).ne')
  refine moving (fun n => hM n _ _) hg i (hK.1 i).isClosed
    (fun f hf => b _ (separate_word hK v (fits_update hg i hf)))
    ((lower_sub _ _).trans (hg i)) (small_support hr ha _ _) ?_
  exact (tendsto_centralDiffQuot _ _).comp hn

omit [Module ℂ V] in
theorem shrink {u w : Word V} {x y : V} {f t : Test}
    (h : Separate d (u ++ (x,f) :: w)) (hs : tsupport t ⊆ tsupport f) :
    Separate d (u ++ (y,t) :: w) := by
  obtain ⟨l,i,b,a,eq⟩ := TargetBareDifferences.ordered u w
  rw [← eq x f] at h
  rw [← eq y t]
  apply separate_word (torus_word h)
  intro j
  by_cases e : j = i
  · simpa only [e,Function.update_self] using hs
  · simp only [Function.update_of_ne e,Set.Subset.rfl]

end
end TargetBareSeeds

#print axioms TargetBareSeeds.lower
#print axioms TargetBareSeeds.lower_sub
#print axioms TargetBareSeeds.small_support
#print axioms TargetBareSeeds.quotient
#print axioms TargetBareSeeds.shrink
