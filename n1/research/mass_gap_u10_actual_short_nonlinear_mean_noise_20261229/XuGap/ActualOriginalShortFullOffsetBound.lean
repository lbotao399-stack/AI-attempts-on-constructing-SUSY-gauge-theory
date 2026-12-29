import XuGap.ActualOriginalShortAffineOffsets
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {p q b:Type} [Fintype p] [Fintype q] [Fintype b]
omit [Fintype b] in
/-- Complete literal original (10.15) affine-source remainder on
an admitted good channel. Both physical direct fine and transported
curvature, predictor noise, and the same original target pullback
are retained. Elementary curvature and noise log Taylor errors
and actual row derivative bounds are named local inputs, not an
independent fitted affine source. No volume factor. -/
theorem actualOriginalShortFullOffsetBound
    (cF cC cN:ℝ) (LF LF0:Matrix p p ℝ) (LC LC0:Matrix q q ℝ)
    (M M0:Matrix (p⊕(p⊕b)) (q⊕q) ℝ)
    (KF KF1:p→ℝ) (KC KC1:q→ℝ) (KN KN1:b→ℝ)
    (t uF eF uC eC eN cLF dLF cLC dLC cLC0 cM dM:ℝ)
    (ht:0≤t) (huF:0≤uF) (heF:0≤eF) (huC:0≤uC) (heC:0≤eC) (heN:0≤eN)
    (hLF:0≤cLF) (hdLF:0≤dLF) (hLC:0≤cLC) (hdLC:0≤dLC) (hLC0:0≤cLC0)
    (hLFrow:∀ k,∑ l,|LF k l|≤cLF)
    (hLFdif:∀ k,∑ l,|(LF-LF0) k l|≤dLF*t)
    (hLCrow:∀ k,∑ l,|LC k l|≤cLC)
    (hLCdif:∀ k,∑ l,|(LC-LC0) k l|≤dLC*t)
    (hLC0row:∀ k,∑ l,|LC0 k l|≤cLC0)
    (hMrow:∀ k,∑ l,|M k l|≤cM)
    (hMdif:∀ k,∑ l,|(M-M0) k l|≤dM*t)
    (hKF:∀ k,|KF1 k|≤uF*t) (hKFe:∀ k,|KF k-KF1 k|≤eF*t^2)
    (hKC:∀ k,|KC1 k|≤uC*t) (hKCe:∀ k,|KC k-KC1 k|≤eC*t^2)
    (hKNe:∀ k,|KN k-KN1 k|≤eN*t^2)
    (k:p⊕(p⊕b)):
    |actualOriginalShortAffineOffsets cF cC cN LF LC M KF KC KN k-
      actualOriginalShortAffineOffsets cF cC cN LF0 LC0 M0 KF1 KC1 KN1 k|≤
      (|cF| * eF+dLF*uF+cLF*eF+|cN| * eN+
        dM*((|cC|+cLC0)*uC)+cM*(|cC| * eC+dLC*uC+cLC*eC))*t^2:=by
  let v0:=actualOriginalShortCoarseTarget cC LC KC
  let v01:=actualOriginalShortCoarseTarget cC LC0 KC1
  let d0:=Sum.elim (cF • KF) (Sum.elim (LF.mulVec KF) (cN • KN))
  let d01:=Sum.elim (cF • KF1) (Sum.elim (LF0.mulVec KF1) (cN • KN1))
  let cV:=(|cC|+cLC0)*uC
  let eV:=|cC| * eC+dLC*uC+cLC*eC
  have hcV:0≤cV:=mul_nonneg (add_nonneg (abs_nonneg _) hLC0) huC
  have heV:0≤eV:=add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) heC) (mul_nonneg hdLC huC)) (mul_nonneg hLC heC)
  have hcv(l:q⊕q):|v01 l|≤cV*t:=
    (actualOriginalShortCoarseTargetBound cC LC LC0 KC KC1 t cLC dLC uC eC cLC0 ht hLC hdLC huC heC hLC0 hLCrow hLCdif hLC0row hKC hKCe l).1
  have hev(l:q⊕q):|v0 l-v01 l|≤eV*t^2:=
    (actualOriginalShortCoarseTargetBound cC LC LC0 KC KC1 t cLC dLC uC eC cLC0 ht hLC hdLC huC heC hLC0 hLCrow hLCdif hLC0row hKC hKCe l).2
  have hPull:=actualOriginalShortTransportedRowQuadratic M M0 v0 v01 t dM cM cV eV ht hcV heV hMrow hMdif hcv hev k
  have hDirect(l:p⊕(p⊕b)):|d0 l-d01 l|≤(|cF| * eF+dLF*uF+cLF*eF+|cN| * eN)*t^2:=by
    rcases l with l|(l|l)
    · simp only [d0,d01,Sum.elim_inl,Pi.smul_apply,smul_eq_mul,←mul_sub,abs_mul]
      have h:=mul_le_mul_of_nonneg_left (hKFe l) (abs_nonneg cF)
      nlinarith [mul_nonneg (mul_nonneg hdLF huF) (sq_nonneg t),mul_nonneg (mul_nonneg hLF heF) (sq_nonneg t),mul_nonneg (mul_nonneg (abs_nonneg cN) heN) (sq_nonneg t)]
    · simp only [d0,d01,Sum.elim_inr,Sum.elim_inl]
      have h:=actualOriginalShortTransportedRowQuadratic LF LF0 KF KF1 t dLF cLF uF eF ht huF heF hLFrow hLFdif hKF hKFe l
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg cF) heF) (sq_nonneg t),mul_nonneg (mul_nonneg (abs_nonneg cN) heN) (sq_nonneg t)]
    · simp only [d0,d01,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,←mul_sub,abs_mul]
      have h:=mul_le_mul_of_nonneg_left (hKNe l) (abs_nonneg cN)
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg cF) heF) (sq_nonneg t),mul_nonneg (mul_nonneg hdLF huF) (sq_nonneg t),mul_nonneg (mul_nonneg hLF heF) (sq_nonneg t)]
  change |(d0 k-M.mulVec v0 k)-(d01 k-M0.mulVec v01 k)|≤_
  rw [show (d0 k-M.mulVec v0 k)-(d01 k-M0.mulVec v01 k)=
      (d0 k-d01 k)-(M.mulVec v0 k-M0.mulVec v01 k) by ring]
  have h:= (abs_sub _ _).trans (add_le_add (hDirect k) hPull)
  dsimp [cV,eV] at h
  convert h using 1; ring
#print axioms actualOriginalShortFullOffsetBound
end
end XuGap
