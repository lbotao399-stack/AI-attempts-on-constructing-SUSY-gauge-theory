import ActualOldNativeRatioResidualCap432
/-! Literal original actual ratio Neumann partial sum and remainder.
For E=A C-I, the exact nonconstant ratio precision is
C⁻¹-A, and the ordered products are (-E)^(k+1) A.
No second inverse or alternative ordering. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
open scoped BigOperators Matrix
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeRatioNeumannPartial432(A C:Matrix G G ℝ)(hC:C.PosDef)(n:ℕ):
    let E:=A*C-1
    (∑k∈Finset.range n,(-E)^(k+1)*A)=C⁻¹-A-(-E)^(n+1)*C⁻¹:=by
  dsimp only
  let E:=A*C-1
  let T:=-E
  have hInv:C*C⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
  have hT:T*C⁻¹=C⁻¹-A:=by
    dsimp [T,E]
    rw [neg_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hInv,Matrix.mul_one]
  have he:A=C⁻¹-T*C⁻¹:=by rw [hT];abel
  change (∑k∈Finset.range n,T^(k+1)*A)=C⁻¹-A-T^(n+1)*C⁻¹
  induction n with
  | zero=>simp [hT]
  | succ n ih=>
    rw [Finset.sum_range_succ,ih]
    have hstep:T^(n+1)*A=T^(n+1)*C⁻¹-T^(n+2)*C⁻¹:=by
      rw [he,Matrix.mul_sub,←Matrix.mul_assoc,←pow_succ]
    rw [hstep]
    abel
theorem actualOldNativeRatioPowerRowCap432(T:Matrix G G ℝ)(δ:ℝ)(hδ:0≤δ)(hT:rowCap T δ)(n:ℕ):
    rowCap (T^n) (δ^n):=by
  induction n with
  | zero=>
    intro i
    simp only [pow_zero,Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  | succ n ih=>
    rw [pow_succ,pow_succ]
    exact actualAbsRowMul _ _ _ _ (by positivity) hδ ih hT
theorem actualOldNativeRatioNeumannRemainder432(A C:Matrix G G ℝ)(hC:C.PosDef)
    (δ B:ℝ)(hδ:0≤δ)(hB:0≤B)(hE:rowCap (A*C-1) δ)(hI:rowCap C⁻¹ B)(n:ℕ):
    rowCap (C⁻¹-A-(∑k∈Finset.range n,(-(A*C-1))^(k+1)*A)) (δ^(n+1)*B):=by
  have hp:=actualOldNativeRatioNeumannPartial432 A C hC n
  dsimp only at hp
  rw [hp,sub_sub_cancel]
  have hN:rowCap (-(A*C-1)) δ:=by
    intro i
    change (∑j:G,|(-(A*C-1)) i j|)≤δ
    simp only [Matrix.neg_apply,abs_neg]
    exact hE i
  exact actualAbsRowMul _ _ _ _ (by positivity) hB
    (actualOldNativeRatioPowerRowCap432 _ δ hδ hN (n+1)) hI
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioNeumannPartial432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioNeumannRemainder432
