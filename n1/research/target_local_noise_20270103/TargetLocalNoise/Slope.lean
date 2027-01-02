import TargetLocalNoise.Origin
import TargetLocalWard.Estimate

/-! Measured and nominal linear responses are compared before application of the common periodic lift. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
open TargetLocalWard Paper
variable {N : ℕ+} {P : Set (Edge N)}

theorem hess_bound {F : X → Y} : ‖hess F‖ ≤ ‖iteratedFDeriv ℝ 2 F 0‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e := (iteratedFDeriv ℝ 2 F 0).le_opNorm ![u,v]
  rw [iteratedFDeriv_two_apply,Fin.prod_univ_two,← mul_assoc] at e
  exact e

theorem perturb {T D : E →L[ℝ] Frame N} {s d : ℝ} (h : Oscillation P T s)
    (hd : ‖D - T‖ ≤ d) : Oscillation P D (s+d) := by
  intro u
  obtain ⟨c,hc⟩ := h u
  refine ⟨c,fun a e he => ?_⟩
  have p := ((D-T).le_opNorm u).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have e1 : ‖D u a e - T u a e‖ ≤ d * ‖u‖ :=
    (norm_le_pi_norm ((D - T) u a) e).trans ((norm_le_pi_norm ((D-T) u) a).trans p)
  rw [add_mul,add_comm]
  rw [← sub_add_sub_cancel (D u a e) (T u a e) (c a e.2)]
  exact (norm_add_le _ _).trans (add_le_add e1 (hc a e he))

theorem slope {ρ : Chart N} {f : GaugeField N → Y} {T D : E →L[ℝ] Frame N}
    (h : PatchLaw ρ P f) (hl : Lifted P) {M s d : ℝ}
    (hf : Outer (readField ρ f) 0 M)
    (hs : 0 ≤ s) (ho : Oscillation P T s) (hd : ‖D - T‖ ≤ d) :
    ‖iteratedFDeriv ℝ 2 (readField ρ f ∘ D) 0‖ ≤ M * (s+d)^2 := by
  have hp := add_nonneg hs ((norm_nonneg _).trans hd)
  exact (quadratic h hl hf.1 hp (perturb ho hd)).trans
    (mul_le_mul_of_nonneg_right (hess_bound.trans (hf.2 _ (by decide))) (sq_nonneg _))

end
end TargetLocalNoise

#print axioms TargetLocalNoise.hess_bound
#print axioms TargetLocalNoise.perturb
#print axioms TargetLocalNoise.slope
