import TargetShortDistance.Smear

/-! Complex multilinearity of the smeared point functions on ordered compact supports. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ} {R : ℝ} {f : Fin m → Test}

/-- Only continuity away from diagonals enters. -/
def Away (G : Points V) : Prop := ∀ k v, ContinuousOn (fun x => G k x v) {x | Function.Injective x}

theorem away (h : Euclidean o G) : Away G := fun k v => (h.smooth k v).continuousOn

def smear (h : Away G) (a : Layout R f) : MultilinearMap ℂ (fun _ : Fin m => V) ℂ where
  toFun v := value G (word v f)
  map_update_add' := by
    intro _ v i x y
    simp only [value_word]
    rw [← integral_add (a.integrable h _) (a.integrable h _)]
    apply integral_congr_ae
    filter_upwards with t
    rw [kernel,kernel,kernel,MultilinearMap.map_update_add,mul_add]
  map_update_smul' := by
    intro _ v i c x
    simp only [value_word,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [kernel,kernel,MultilinearMap.map_update_smul,smul_eq_mul,mul_left_comm]

theorem smear_apply (h : Away G) (a : Layout R f) (v : Fin m → V) :
    smear h a v = value G (word v f) := rfl

omit [AddCommGroup V] [Module ℂ V] in
theorem of_order {v : Fin m → V} (e : Decreasing (word v f)) : ∃ R, Layout R f := by
  have he (i : Fin m) : (v i,f i) ∈ word v f := List.mem_ofFn.mpr ⟨i,rfl⟩
  have hc (i : Fin m) : HasCompactSupport (f i) := e.1 _ (he i)
  have hk : IsCompact (⋃ i, tsupport (f i)) := isCompact_iUnion hc
  obtain ⟨R,hR⟩ := (hk.image (continuous_apply 3 |>.comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)))).bddAbove
  refine ⟨R,hc,fun i x hx => ?_,fun i k hik => ⟨hc i,hc k,?_⟩⟩
  · exact hR (Set.mem_image_of_mem _ (Set.mem_iUnion.mpr ⟨i,hx⟩))
  · exact List.pairwise_ofFn.mp e.2 hik

end
end TargetReconstruction.ShortTest
