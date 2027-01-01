import TargetStressTransfer.Fixed

/-! Four diagonal evaluations suffice for each pair of vectors and no self-adjointness is assumed. The factor two is the general complex numerical-radius loss. -/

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
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
omit [CompleteSpace H] in
theorem numerical_bound (T : Op) {c : ℝ} (p : 0 ≤ c)
    (a : ∀ x : H, ‖⟪T x,x⟫_ℂ‖ ≤ c * ‖x‖^2) :
    ‖T‖ ≤ 2*c := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) ?_
  intro x y hx hy
  refine (Complex.re_le_norm _).trans ?_
  have s (w : H) (u : ‖w‖ = 1) :
      ‖⟪T (x+w),x+w⟫_ℂ - ⟪T (x-w),x-w⟫_ℂ‖ ≤ c*4 := by
    refine (norm_sub_le _ _).trans (((add_le_add (a _) (a _))).trans_eq ?_)
    rw [← mul_add,parallelogram_law_with_norm ℂ,hx,u]
    ring
  let d (w : H) := ⟪T.toLinearMap (x+w),x+w⟫_ℂ - ⟪T.toLinearMap (x-w),x-w⟫_ℂ
  have e : ⟪T x,y⟫_ℂ = (d y - Complex.I * d (Complex.I • y))/4 := by
    exact (inner_map_polarization' T.toLinearMap x y).trans (by simp only [d,mul_sub];ring)
  rw [e,norm_div,show ‖(4:ℂ)‖ = 4 by norm_num]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add (s y hy) (s _ (by rw [norm_smul,Complex.norm_I,hy,mul_one]))).trans_eq
    (by ring)

end
end TargetStressTransfer

#print axioms TargetStressTransfer.numerical_bound
