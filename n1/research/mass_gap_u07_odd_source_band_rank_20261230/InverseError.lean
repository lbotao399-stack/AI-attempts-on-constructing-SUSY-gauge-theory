import ParityRank.Factor

/-! Pay the error on a true low interval by the difference tested on the full inverse. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]
variable [DecidableEq ι] {K E D : Matrix ι ι ℂ} {m v : ℝ}

omit [Fintype α] in
theorem inverse_identity (h : K * (D+(m:ℂ) • (1-D)) = 1-D)
    (p : E*E = E) (c : E*D = D*E) (F : Matrix α ι ℂ) :
    F*E = (F*K)*((m:ℂ) • E + ((1-m:ℝ):ℂ) • (D*E)) + F*E*(D*E) := by
  have e : (m:ℂ) • E + ((1-m:ℝ):ℂ) • (D*E) = (D+(m:ℂ) • (1-D))*E := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,
      Matrix.one_mul]
    module
  rw [e,Matrix.mul_assoc F K,← Matrix.mul_assoc K,h,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_assoc F E,← Matrix.mul_assoc E D,c,Matrix.mul_assoc D,p]
  abel

theorem combine (he : ‖E‖ ≤ 1) (hv : ‖D*E‖ ≤ v) (hm : 0 ≤ m) (ha : m ≤ 1) :
    ‖(m:ℂ) • E + ((1-m:ℝ):ℂ) • (D*E)‖ ≤ m + (1-m)*v := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hm,abs_of_nonneg (sub_nonneg.mpr ha)]
  exact add_le_add (mul_le_of_le_one_right hm he)
    (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ha))

theorem inverse_cost (h : K * (D+(m:ℂ) • (1-D)) = 1-D)
    (p : E*E = E) (c : E*D = D*E) (he : ‖E‖ ≤ 1)
    (hm : 0 ≤ m) (ha : m ≤ 1) (hv : ‖D*E‖ ≤ v) (hs : v ≤ 1/2) (F : Matrix α ι ℂ) :
    ‖F*E‖ ≤ ‖F*K‖ * (m+2*v) := by
  have a : ‖F*E‖ ≤ ‖F*K‖ * (m+(1-m)*v) + ‖F*E‖ * v := by
    conv_lhs => rw [inverse_identity h p c F]
    refine (norm_add_le _ _).trans (add_le_add ((l2_opNorm_mul _ _).trans ?_)
      ((l2_opNorm_mul _ _).trans ?_))
    · exact mul_le_mul_of_nonneg_left (combine he hv hm ha) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  have bv : 0 ≤ v := le_trans (norm_nonneg _) hv
  apply le_of_mul_le_mul_left _ (show 0 < 1-v by linarith)
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (F*K)) bv) (show 0 ≤ 1-2*v by linarith)]

#print axioms ParityRank.inverse_identity
#print axioms ParityRank.combine
#print axioms ParityRank.inverse_cost

end ParityRank
end
