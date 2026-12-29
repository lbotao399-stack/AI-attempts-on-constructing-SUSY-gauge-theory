import XuGap.ActualOriginalShortTransportedRowQuadratic
namespace XuGap
noncomputable section
open Matrix
open scoped BigOperators Matrix
variable {p q b:Type} [Fintype p] [Fintype q] [Fintype b]
/-- Literal original no-hole good-channel (10.7) v0: direct coarse
curvature and the same actual transported coarse curvature. Clamp
and retained-row selector are one on the admitted good branch. -/
def actualOriginalShortCoarseTarget (cC:ℝ) (LC:Matrix q q ℝ) (KC:q→ℝ):q⊕q→ℝ:=
  Sum.elim (cC • KC) (LC.mulVec KC)
/-- Literal three original actual affine constant rows (10.15),
fine direct, fine transported, and rooted predictor noise.
The shared original v,z is M applied to the actual coarse target. -/
def actualOriginalShortAffineOffsets
    (cF cC cN:ℝ) (LF:Matrix p p ℝ) (LC:Matrix q q ℝ)
    (M:Matrix (p⊕(p⊕b)) (q⊕q) ℝ) (KF:p→ℝ) (KC:q→ℝ) (KN:b→ℝ):p⊕(p⊕b)→ℝ:=
  Sum.elim (cF • KF) (Sum.elim (LF.mulVec KF) (cN • KN))-
    M.mulVec (actualOriginalShortCoarseTarget cC LC KC)
/-- Actual original coarse target remainder. A fixed direct
square-root coefficient multiplies the literal curvature log
remainder; the same transported row contributes its row change
times weak curvature. -/
theorem actualOriginalShortCoarseTargetBound
    (cC:ℝ) (LC LC0:Matrix q q ℝ) (KC KC1:q→ℝ)
    (t cL cD cX cE cL0:ℝ)
    (ht:0≤t) (hL:0≤cL) (hD:0≤cD) (hX:0≤cX) (hE:0≤cE) (hL0:0≤cL0)
    (hrow:∀ k,∑ l,|LC k l|≤cL)
    (hDel:∀ k,∑ l,|(LC-LC0) k l|≤cD*t)
    (hrow0:∀ k,∑ l,|LC0 k l|≤cL0)
    (hx:∀ l,|KC1 l|≤cX*t) (he:∀ l,|KC l-KC1 l|≤cE*t^2)
    (k:q⊕q):
    |actualOriginalShortCoarseTarget cC LC0 KC1 k|≤(|cC|+cL0)*cX*t ∧
    |actualOriginalShortCoarseTarget cC LC KC k-actualOriginalShortCoarseTarget cC LC0 KC1 k|≤
      (|cC| *cE+cD*cX+cL*cE)*t^2:=by
  rcases k with k|k
  · simp only [actualOriginalShortCoarseTarget,Sum.elim_inl,Pi.smul_apply,smul_eq_mul]
    constructor
    · rw [abs_mul]
      have h:=mul_le_mul_of_nonneg_left (hx k) (abs_nonneg cC)
      nlinarith [mul_nonneg (mul_nonneg hL0 hX) ht]
    · rw [←mul_sub,abs_mul]
      have h:=mul_le_mul_of_nonneg_left (he k) (abs_nonneg cC)
      nlinarith [mul_nonneg (mul_nonneg hD hX) (sq_nonneg t),mul_nonneg (mul_nonneg hL hE) (sq_nonneg t)]
  · simp only [actualOriginalShortCoarseTarget,Sum.elim_inr]
    constructor
    · have h:=actualOriginalShortRowBound LC0 KC1 cL0 (cX*t) (mul_nonneg hX ht) hrow0 hx k
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg cC) hX) ht]
    · have h:=actualOriginalShortTransportedRowQuadratic LC LC0 KC KC1 t cD cL cX cE ht hX hE hrow hDel hx he k
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg cC) hE) (sq_nonneg t)]
#print axioms actualOriginalShortCoarseTargetBound
end
end XuGap
