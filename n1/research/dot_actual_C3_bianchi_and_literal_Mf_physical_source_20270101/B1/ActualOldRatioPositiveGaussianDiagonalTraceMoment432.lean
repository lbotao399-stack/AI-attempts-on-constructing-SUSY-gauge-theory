import ActualOldRatioPositiveGaussianDiagonalPartition432

/-! Actual positive endpoint diagonal tilt moment, avoiding
ambient dimension factor by the determinant trace. True
square-root covariance and orthogonal spectral receipts are
of the same original positive Gaussian precision. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable (Q B U:Matrix I I ℝ)(d λ:I→ℝ)(p r s2:ℝ)
local notation "D"=>Matrix.diagonal d
local notation "T"=>(2*p)•(B*D*B)
local notation "Qp"=>Q-(2*p)•D
variable (hBQ:B*Q*B=1)(hB:IsUnit B)
variable (hU:U*U.transpose=1)
variable (hEig:T=U*Matrix.diagonal λ*U.transpose)
variable (hp:0≤p)(hr:0≤r)(hr1:r<1)(hs2:0≤s2)
variable (hd:∀i,0≤d i)(hλ:∀i,0≤λ i∧λ i≤r)

theorem actualOldRatioDiagonalTraceWhiten432:B*Qp*B=1-T:=by
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,hBQ]

theorem actualOldRatioDiagonalTraceDetRatio432:
    Q.det/Qp.det=(∏i:I,(1-λ i))⁻¹:=by
  have hQdet:=congrArg Matrix.det hBQ
  have hPdet:=congrArg Matrix.det (actualOldRatioDiagonalTraceWhiten432 Q B d p hBQ)
  have ht:1-T=U*Matrix.diagonal (fun i=>1-λ i)*U.transpose:=by
    rw [hEig]
    have hD:Matrix.diagonal (fun i:I=>1-λ i)=1-Matrix.diagonal λ:=by
      ext i j
      by_cases hij:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
    rw [hD,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hU]
  rw [ht,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal] at hPdet
  simp only [Matrix.det_mul,Matrix.det_one] at hQdet
  have hUd:=congrArg Matrix.det hU
  simp only [Matrix.det_mul,Matrix.det_one] at hUd
  have hP: B.det*Qp.det*B.det=∏i:I,1-λ i:=by nlinarith [hPdet,hUd]
  have hb:B.det≠0:=(Matrix.isUnit_det.mpr hB).ne_zero
  have hl:(∏i:I,1-λ i)≠0:=Finset.prod_ne_zero_iff.mpr
    (fun i _=>(sub_pos.mpr ((hλ i).2.trans_lt hr1)).ne')
  field_simp [hb,hl]
  nlinarith [hP,hQdet]

theorem actualOldRatioLogReserve432(x:ℝ)(hx:0≤x)(hx1:x≤r):
    -Real.log (1-x)≤x/(1-r):=by
  have hpos:0<1-x:=by linarith
  have hrpos:0<1-r:=by linarith
  have h:=Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  calc
    _≤(1-x)⁻¹-1:=h
    _=x/(1-x):=by field_simp [hpos.ne'];ring
    _≤_:=div_le_div_of_nonneg_left hx hrpos (by linarith)

/-- Exact trace receipt of the same actual U spectrum:
sum λ = Tr(2p B D B)=2p Tr(PD) ≤2p s² sum d.
No arbitrary eigenvalue fit or ambient dimension count. -/
variable (hTrace:(∑i:I,λ i)≤2*p*s2*(∑i:I,d i))

theorem actualOldRatioDiagonalTraceDetBound432:
    Real.sqrt ((∏i:I,(1-λ i))⁻¹)≤
      Real.exp (p*s2*(∑i:I,d i)/(1-r)):=by
  have hpos:∀i:I,0<1-λ i:=fun i=>sub_pos.mpr ((hλ i).2.trans_lt hr1)
  have hprod:0<∏i:I,1-λ i:=Finset.prod_pos fun i _=>hpos i
  have hLog:(-∑i:I,Real.log (1-λ i))≤(∑i:I,λ i)/(1-r):=by
    rw [←Finset.sum_neg_distrib,Finset.sum_div]
    exact Finset.sum_le_sum (fun i _=>actualOldRatioLogReserve432 r hr1 (λ i) (hλ i).1 (hλ i).2)
  have hExp:Real.sqrt ((∏i:I,1-λ i)⁻¹)=
      Real.exp ((-∑i:I,Real.log (1-λ i))/2):=by
    rw [Real.log_prod _ (fun i _=>(hpos i).ne'),←Real.log_inv,
      Real.exp_div_two_eq_sqrt (inv_nonneg.mpr hprod.le)]
  rw [hExp]
  apply Real.exp_le_exp.mpr
  have h:=div_le_div_of_nonneg_right hTrace (by linarith:0≤1-r)
  linarith

theorem actualOldRatioPositiveGaussianDiagonalTraceMoment432
    (hPD:Q.PosDef)(hShift:Qp.PosDef):
    ‖∫z:I→ℝ,(Real.exp(p*(∑i:I,d i*(z i)^2)):ℂ)*
      actualComplexDensity Q 1 z‖≤Real.exp (p*s2*(∑i:I,d i)/(1-r)):=by
  rw [actualOldRatioPositiveGaussianDiagonalPartitionExact432 Q d p hPD hShift,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),←Real.sqrt_div hPD.det_pos.le,
    actualOldRatioDiagonalTraceDetRatio432 Q B U d λ p hBQ hB hU hEig]
  exact actualOldRatioDiagonalTraceDetBound432 d λ p r s2 hr1 hλ hTrace

end
end Step17Source.Occupied.Marked
