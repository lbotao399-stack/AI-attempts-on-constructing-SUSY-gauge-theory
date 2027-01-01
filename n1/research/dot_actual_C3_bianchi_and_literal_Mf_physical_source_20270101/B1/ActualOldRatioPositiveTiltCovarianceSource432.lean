import ActualOldRatioPositiveGaussianDiagonalTraceMoment432

/-! Same original positive Gaussian moment's diagonal tilt.
Exact shifted inverse from actual square-root covariance and
true orthogonal spectral receipt of T=2p BDB. Bound only the
positive tilted coordinate moments (not a physical refit).
Source-only. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable (Q B U:Matrix I I ℝ)(d λ:I→ℝ)(p r s2:ℝ)
local notation "D"=>Matrix.diagonal d
local notation "T"=>(2*p)•(B*D*B)
local notation "Qp"=>Q-(2*p)•D
variable (hB:IsUnit B)(hBS:B.transpose=B)
variable (hBQ:B*Q*B=1)(hU:U.transpose*U=1)(hU':U*U.transpose=1)
variable (hEig:T=U*Matrix.diagonal λ*U.transpose)
variable (hr1:r<1)(hλ:∀i,0≤λ i∧λ i≤r)

theorem actualOldRatioPositiveTiltWhitenInv432:
    (1-T)⁻¹=U*Matrix.diagonal(fun i=>(1-λ i)⁻¹)*U.transpose:=by
  apply Matrix.inv_eq_right_inv
  have ht:1-T=U*Matrix.diagonal(fun i=>1-λ i)*U.transpose:=by
    rw [hEig]
    have hD:Matrix.diagonal(fun i:I=>1-λ i)=1-Matrix.diagonal λ:=by
      ext i j
      by_cases hij:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
    rw [hD,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hU']
  rw [ht]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc U.transpose U,hU,Matrix.one_mul,
    ←Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  have he:(fun i:I=>(1-λ i)*(1-λ i)⁻¹)=fun _=>1:=by
    funext i
    exact mul_inv_cancel₀ (sub_pos.mpr ((hλ i).2.trans_lt hr1)).ne'
  rw [he,Matrix.diagonal_one,Matrix.one_mul,hU']

theorem actualOldRatioPositiveTiltCovarianceExact432:
    Qp⁻¹=(B*U)*Matrix.diagonal(fun i=>(1-λ i)⁻¹)*(B*U).transpose:=by
  have hWh:=actualOldRatioDiagonalTraceWhiten432 Q B d p hBQ
  have hQp:Qp=B⁻¹*(1-T)*B⁻¹:=by
    rw [←hWh]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc B⁻¹ B,Matrix.nonsing_inv_mul _ hB,Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hB,Matrix.mul_one]
  rw [hQp,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_inv,
    actualOldRatioPositiveTiltWhitenInv432 B U d λ p r hU hU' hEig hr1 hλ,
    Matrix.transpose_mul,hBS]
  simp only [Matrix.mul_assoc]

variable (hDiag:∀i,(B*B) i i≤s2)

theorem actualOldRatioPositiveTiltCovarianceCoordinate432(i:I):
    Qp⁻¹ i i≤s2/(1-r):=by
  rw [actualOldRatioPositiveTiltCovarianceExact432 Q B U d λ p r hB hBS hBQ hU hU' hEig hr1 hλ]
  let V:=B*U
  have hRow:(∑j:I,(V i j)^2)=(B*B) i i:=by
    have he:V*V.transpose=B*B:=by
      unfold V
      rw [Matrix.transpose_mul,hBS]
      simp only [Matrix.mul_assoc]
      rw [←Matrix.mul_assoc U U.transpose,hU',Matrix.one_mul]
    have h:=congrFun (congrFun he i) i
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two] using h
  change (V*Matrix.diagonal(fun i=>(1-λ i)⁻¹)*V.transpose) i i≤_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  calc
    _=∑j:I,(V i j)^2*(1-λ j)⁻¹:=by apply Finset.sum_congr rfl;intro j _;ring
    _≤∑j:I,(V i j)^2*(1-r)⁻¹:=by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (inv_le_inv₀ (sub_pos.mpr hr1) (sub_pos.mpr ((hλ j).2.trans_lt hr1)) |>.mpr (by linarith [(hλ j).2]))
        (sq_nonneg _)
    _=(B*B) i i*(1-r)⁻¹:=by rw [←Finset.sum_mul,hRow]
    _≤_:=by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hDiag i) (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))

end
end Step17Source.Occupied.Marked
