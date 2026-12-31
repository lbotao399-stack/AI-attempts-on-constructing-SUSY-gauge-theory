import OriginalActualRowColQuadratic851
import XuGap.OriginalSelectedGaussianScoreMoment944

/-! Literal same used physical Gaussian's first fixed-Z positive
log-density derivative majorant. C is the actual used covariance
compression, not full inverse restricted to I. Analytic derivative
source and held Haar Jacobian remain explicit; native L2 receiver
is the existing normalized actual comparison Gaussian. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory XuGap.ActualRowColQuadratic851 XuGap
open scoped BigOperators Matrix ENNReal
variable {I:Type}[Fintype I][DecidableEq I]

theorem actualFirstTraceRowBound432 (T:Matrix I I ℝ)(K:ℝ)
    (hT:rowCap T K):|trace T|≤(Fintype.card I:ℝ)*K:=by
  unfold Matrix.trace
  calc
    _≤∑ i:I,|T i i|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i:I,K:=Finset.sum_le_sum (fun i _=>
      (Finset.single_le_sum (fun j _=>abs_nonneg (T i j)) (Finset.mem_univ i)).trans (hT i))
    _=_:=by simp

def actualFirstUsedLogScoreMajorant432 (H C1 H1:Matrix I I ℝ)
    (b:ℝ)(z:I→ℝ):ℝ:=
  (1/2:ℝ)*|trace (H*C1)|+(b/2)*|z ⬝ᵥ (H1 *ᵥ z)|

/-- b is the actual |β/y| or real comparison ratio. C1 and H1
are the actual linked C and inverse derivatives supplied by the
same fixed used subset. -/
theorem actualFirstUsedLogScoreMajorant_cap432
    (H C1 H1:Matrix I I ℝ)(b K D J:ℝ)
    (hb:0≤b)(hK:0≤K)(hD:0≤D)(hJ:0≤J)
    (hH:rowCap H K)(hC:rowCap C1 D)
    (hh:rowCap H1 J)(hc:colCap H1 J)(z:I→ℝ):
    0≤actualFirstUsedLogScoreMajorant432 H C1 H1 b z ∧
    actualFirstUsedLogScoreMajorant432 H C1 H1 b z≤
      (K*D*(Fintype.card I:ℝ)+b*J)*(1+∑ i:I,(z i)^2):=by
  have htr:=actualFirstTraceRowBound432 (H*C1) (K*D)
    (actualAbsRowMul H C1 K D hK hD hH hC)
  have hq:=actualQuadraticAbs H1 J hh hc z
  have hs:0≤∑ i:I,(z i)^2:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  unfold actualFirstUsedLogScoreMajorant432
  constructor
  · positivity
  · have ht:=mul_le_mul_of_nonneg_left htr (by norm_num:0≤(1/2:ℝ))
    have hv:=mul_le_mul_of_nonneg_left hq (by positivity:0≤b/2)
    have hcard:0≤(Fintype.card I:ℝ):=by positivity
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hK hD) hcard) hs,
      mul_nonneg (mul_nonneg hb hJ) hs]

theorem actualFirstUsedLogScoreMajorant_LTwo432
    (H C1 H1 C_real Q:Matrix I I ℝ)(b K D J Bcov:ℝ)
    (hb:0≤b)(hK:0≤K)(hD:0≤D)(hJ:0≤J)(hBcov:0<Bcov)
    (hH:rowCap H K)(hC:rowCap C1 D)(hh:rowCap H1 J)(hc:colCap H1 J)
    (hQ:Q.PosDef)(hQreal:Q*C_real=1)
    (hcov:(Bcov • (1:Matrix I I ℝ)-C_real).PosSemidef):
    (∫⁻ z,ENNReal.ofReal ((actualFirstUsedLogScoreMajorant432 H C1 H1 b z)^2)
      ∂originalGaussianMeasure944 Q)≤
      ENNReal.ofReal ((K*D*(Fintype.card I:ℝ)+b*J)^2*
        (2:ℕ).factorial*(4*(1+Bcov)*((Fintype.card I:ℝ)+1))^2*Real.exp (3/4)):=by
  exact originalSelectedGaussianScoreLTwo944 C_real Q hBcov (by positivity)
    hQ hQreal hcov 1 (actualFirstUsedLogScoreMajorant432 H C1 H1 b)
    (fun z=>by simpa only [pow_one] using
      actualFirstUsedLogScoreMajorant_cap432 H C1 H1 b K D J hb hK hD hJ hH hC hh hc z)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstUsedLogScoreMajorant_LTwo432
