import TargetStressTransfer.OrbitDerivative

/-! On low-energy vectors the derivative of a translated matrix element is exactly the momentum commutator times its direction phase. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
omit [CompleteSpace H] in
theorem entry_diff {v w : H} (hv : v ∈ U.smooth) (hw : w ∈ U.smooth)
    (A : Op) : Differentiable ℝ (entry U A v w) := by
  have d (y : H) (h : y ∈ U.smooth) : Differentiable ℝ (fun x => U.trans (-x) y) :=
    ((show ContDiff ℝ ∞ (fun x => U.trans x y) from h).differentiable (by simp)).comp
      differentiable_id.neg
  exact (d _ hv).inner ℂ ((A.restrictScalars ℝ).differentiable.comp (d _ hw))

theorem entry_deriv (sp : U.SpectrumIn forwardCone)
    {F : ℝ} {v w : H} (hv : v ∈ U.low F) (hw : w ∈ U.low F)
    (A : Op) (x : E4) (μ : Fin 4) :
    fderiv ℝ (entry U A v w) x (axis μ) =
      phase μ * entry U (changeBy (momentum U F μ) A) v w x := by
  have path : HasDerivAt (fun t : ℝ => x + t • axis μ) (axis μ) 0 := by
    have c : HasDerivAt (fun t : ℝ => t • axis μ) (axis μ) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (axis μ)
    exact c.const_add x
  have dif := (entry_diff U (smooth_low U sp hv) (smooth_low U sp hw) A x).hasFDerivAt
  have line := (show HasFDerivAt (entry U A v w) (fderiv ℝ (entry U A v w) x)
      (x + (0:ℝ) • axis μ) from by simpa using dif).comp_hasDerivAt (0:ℝ) path
  have b := (backwards U sp hv μ x).inner ℂ
    ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) (backwards U sp hw μ x))
  refine (line.unique b).trans ?_
  have eA (z : H) : (A.restrictScalars ℝ) z = A z := rfl
  simp only [Function.comp_apply, zero_smul, add_zero, eA,
    map_smul, entry, changeBy, sub_apply, mul_apply_eq_comp,inner_sub_right,
    inner_smul_right,inner_smul_left, map_neg, phase_conj,move_star (momentum_star U F μ)]
  ring

end
end TargetStressTransfer

#print axioms TargetStressTransfer.entry_diff
#print axioms TargetStressTransfer.entry_deriv
