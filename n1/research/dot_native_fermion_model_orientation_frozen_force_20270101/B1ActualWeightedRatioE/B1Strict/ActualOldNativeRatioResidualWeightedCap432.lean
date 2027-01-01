import ActualOldNativeRatioResidualCap432
/-! Actual ratio E weighted row/column cap. A small true physical
window defect survives symmetrizing and left multiplying by the
same full Gram; no signed cancellation used. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
 XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualPrincipalPathPower851
 XuGap.ActualPhysicalWindowDecay851
open scoped Matrix BigOperators
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
def actualOldNativeWeightBoth432(d:G→G→ℝ)(σ:ℝ)(A:Matrix G G ℝ)(B:ℝ):Prop:=
  (∀i,∑j,weightAbs d σ A i j≤B)∧(∀j,∑i,weightAbs d σ A i j≤B)
theorem actualOldNativeWeightBothMul432(d:G→G→ℝ)(σ:ℝ)(hσ:0≤σ)
    (htri:∀i j k,d i j≤d i k+d k j)(A C:Matrix G G ℝ)(B K:ℝ)(hB:0≤B)(hK:0≤K)
    (hA:actualOldNativeWeightBoth432 d σ A B)(hC:actualOldNativeWeightBoth432 d σ C K):
    actualOldNativeWeightBoth432 d σ (A*C) (B*K):=by
  let W:=weightAbs d σ A
  let V:=weightAbs d σ C
  have hr:=actualAbsRowMul W V B K hB hK ((actualWeightPriceRow _ _ _ _).mp hA.1) ((actualWeightPriceRow _ _ _ _).mp hC.1)
  have hc:=actualAbsColMul W V B K hB hK ((actualWeightPriceCol _ _ _ _).mp hA.2) ((actualWeightPriceCol _ _ _ _).mp hC.2)
  constructor
  · intro i
    exact (Finset.sum_le_sum (fun j _=>actualWeightedMultiply d σ hσ htri A C i j)).trans
      ((Finset.sum_le_sum (fun j _=>le_abs_self ((W*V) i j))).trans (hr i))
  · intro j
    exact (Finset.sum_le_sum (fun i _=>actualWeightedMultiply d σ hσ htri A C i j)).trans
      ((Finset.sum_le_sum (fun i _=>le_abs_self ((W*V) i j))).trans (hc j))
theorem actualOldNativeWeightBothSym432(d:G→G→ℝ)(σ:ℝ)(hsym:∀i j,d i j=d j i)
    (A:Matrix G G ℝ)(B:ℝ)(hA:actualOldNativeWeightBoth432 d σ A B):
    actualOldNativeWeightBoth432 d σ ((1/2:ℝ)•(A+Aᵀ)) B:=by
  have he(i j:G):weightAbs d σ ((1/2:ℝ)•(A+Aᵀ)) i j≤
      (1/2:ℝ)*(weightAbs d σ A i j+weightAbs d σ A j i):=by
    unfold weightAbs
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.transpose_apply,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤1/2)]
    rw [←hsym i j]
    have hb:=mul_le_mul_of_nonneg_left (abs_add_le (A i j) (A j i)) (show 0≤(1/2:ℝ)*Real.exp (σ*d i j) by positivity)
    nlinarith only [hb]
  constructor
  · intro i
    calc
      _≤∑j:G,(1/2:ℝ)*(weightAbs d σ A i j+weightAbs d σ A j i):=Finset.sum_le_sum (fun j _=>he i j)
      _=(1/2:ℝ)*((∑j:G,weightAbs d σ A i j)+∑j:G,weightAbs d σ A j i):=by rw [←Finset.mul_sum,Finset.sum_add_distrib]
      _≤_:=by linarith [hA.1 i,hA.2 i]
  · intro j
    calc
      _≤∑i:G,(1/2:ℝ)*(weightAbs d σ A i j+weightAbs d σ A j i):=Finset.sum_le_sum (fun i _=>he i j)
      _=(1/2:ℝ)*((∑i:G,weightAbs d σ A i j)+∑i:G,weightAbs d σ A j i):=by rw [←Finset.mul_sum,Finset.sum_add_distrib]
      _≤_:=by linarith [hA.1 j,hA.2 j]
theorem actualOldNativeRatioResidualWeightedCap432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(hA:A.PosDef)(d:G→G→ℝ)(σ:ℝ)(hσ:0≤σ)
    (hsym:∀i j,d i j=d j i)(htri:∀i j k,d i j≤d i k+d k j)(B K ε:ℝ)
    (hB:0≤B)(hK:0≤K)(hε:0≤ε)(hAR:actualOldNativeWeightBoth432 d σ A B)
    (hIR:actualOldNativeWeightBoth432 d σ A⁻¹ K)
    (hER:actualOldNativeWeightBoth432 d σ (actualDefect A O 0) ε):
    actualOldNativeWeightBoth432 d σ (A*actualSymCovariance A O-1) (B*(K*ε)):=by
  let F:=A⁻¹*actualDefect A O 0
  let D:=(1/2:ℝ)•(F+Fᵀ)
  have hF:actualOldNativeWeightBoth432 d σ F (K*ε):=actualOldNativeWeightBothMul432 d σ hσ htri A⁻¹ (actualDefect A O 0) K ε hK hε hIR hER
  have hD:actualOldNativeWeightBoth432 d σ D (K*ε):=actualOldNativeWeightBothSym432 d σ hsym F (K*ε) hF
  have he:actualSymCovariance A O-A⁻¹=D:=actualSymErrorIdentity A hA O
  have hInv:A*A⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hEq:A*actualSymCovariance A O-1=A*D:=by rw [←he,Matrix.mul_sub,hInv]
  rw [hEq]
  exact actualOldNativeWeightBothMul432 d σ hσ htri A D B (K*ε) hB (mul_nonneg hK hε) hAR hD
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioResidualWeightedCap432
