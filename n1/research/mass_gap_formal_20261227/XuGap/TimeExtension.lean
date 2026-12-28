import XuGap.PositiveBoundary
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Analytic extension of one energy block

After removing the central frequency j there is a bounded generator
of norm at most one. The remaining exponential bound is independent
of j on the whole closed upper half-plane inside each bounded disk.
-/
noncomputable section
open Filter Topology Set NormedSpace
namespace XuGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem operator_exp_bound (B : E →L[ℂ] E) :
    ‖exp ℂ B‖ ≤ Real.exp ‖B‖ := by
  rw [Real.exp_eq_exp_ℝ]
  apply (exp_series_hasSum_exp' (𝕂 := ℂ) B).norm_le_of_bounded
    (exp_series_hasSum_exp' (𝕂 := ℝ) ‖B‖)
  intro n
  refine (norm_smul ((n.factorial:ℂ)⁻¹) (B^n)).trans_le ?_
  rw [smul_eq_mul,norm_inv,Complex.norm_natCast]
  have hp : ‖B^n‖ ≤ ‖B‖^n := by
    rcases n.eq_zero_or_pos with hn | hn
    · rw [hn,pow_zero,pow_zero]
      exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' B hn
  exact mul_le_mul_of_nonneg_left hp (by positivity)

def blockPhase (j : ℕ) (z : ℂ) := Complex.exp (z * (j * Complex.I))

def raisedBlock (j : ℕ) (B : E →L[ℂ] E) (u : E) (z : ℂ) :=
  blockPhase j z • exp ℂ (z • B) u

def blockGenerator (j : ℕ) (B : E →L[ℂ] E) : E →L[ℂ] E :=
  ((j:ℂ) * Complex.I) • 1 + B

omit [CompleteSpace E] in
theorem raisedBlock_origin (j : ℕ) (B : E →L[ℂ] E) (u : E) : raisedBlock j B u 0 = u := by
  simp [raisedBlock,blockPhase,exp_zero]

theorem blockPhase_bound (j : ℕ) {z : ℂ} (hz : z ∈ upperEdge) : ‖blockPhase j z‖ ≤ 1 := by
  rw [blockPhase, Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re,Complex.natCast_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,sub_zero,mul_one]
  exact sub_nonpos.mpr (mul_nonneg (show 0 ≤ z.im from hz) (by positivity))

theorem raisedBlock_bound (j : ℕ) {B : E →L[ℂ] E} (h : ‖B‖ ≤ 1)
    (u : E) {z : ℂ} (hz : z ∈ upperEdge) :
    ‖raisedBlock j B u z‖ ≤ Real.exp ‖z‖ * ‖u‖ := by
  unfold raisedBlock
  rw [norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (blockPhase_bound j hz)).trans ?_
  refine ((exp ℂ (z • B)).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    ((operator_exp_bound _).trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _))
  exact (norm_smul z B).trans_le (mul_le_of_le_one_right (norm_nonneg _) h)

omit [CompleteSpace E] in
theorem blockGenerator_bound (j : ℕ) {B : E →L[ℂ] E} (h : ‖B‖ ≤ 1)
    (u : E) : ‖blockGenerator j B u‖ ≤ (1+(j:ℝ)) * ‖u‖ := by
  change ‖((j:ℂ)*Complex.I) • u + B u‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_mul,Complex.norm_natCast,Complex.norm_I,mul_one]
  linarith [B.le_of_opNorm_le h u]

theorem raisedBlock_diff (j : ℕ) (B : E →L[ℂ] E) (u : E) (z : ℂ) :
    HasDerivAt (raisedBlock j B u) (blockGenerator j B (raisedBlock j B u z)) z := by
  have h₀ := ((hasDerivAt_id' z).mul_const ((j:ℂ)*Complex.I)).cexp
  have h₁ := (hasDerivAt_exp_smul_const' B z).clm_apply (hasDerivAt_const z u)
  have h := h₀.smul h₁
  simp only [one_mul,map_zero,add_zero,ContinuousLinearMap.mul_apply] at h
  convert h using 1
  change ((j:ℂ)*Complex.I) • (blockPhase j z • exp ℂ (z • B) u) +
    B (blockPhase j z • exp ℂ (z • B) u) = _
  rw [map_smul,smul_smul,mul_comm _ (blockPhase j z)]
  exact add_comm _ _

theorem linear_motion (A : E →L[ℂ] E) (X : ℝ → E)
    (h : ∀ t, HasDerivAt X (A (X t)) t) (t : ℝ) :
    X t = exp ℂ ((t : ℂ) • A) (X 0) := by
  let g (s : ℝ) := exp ℂ ((-(s:ℂ)) • A) (X s)
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have hc := (hasDerivAt_exp_smul_const A (-(s:ℂ))).scomp s
      (Complex.ofRealCLM.hasDerivAt (x := s)).neg
    have hc' := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hc
    have hd := hc'.clm_apply (h s)
    simpa [Function.comp_def,ContinuousLinearMap.mul_apply,g] using hd
  have he := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  change exp ℂ ((-(t:ℂ)) • A) (X t) = exp ℂ ((-(↑(0:ℝ):ℂ)) • A) (X 0) at he
  rw [Complex.ofReal_zero,neg_zero,zero_smul,exp_zero,ContinuousLinearMap.one_apply] at he
  rw [← he,neg_smul,← ContinuousLinearMap.mul_apply,
    ← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  rfl

theorem raisedBlock_real (j : ℕ) (B : E →L[ℂ] E) (X : ℝ → E)
    (h : ∀ t, HasDerivAt X (blockGenerator j B (X t)) t) (t : ℝ) :
    raisedBlock j B (X 0) t = X t := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => raisedBlock j B (X 0) u)
      (blockGenerator j B (raisedBlock j B (X 0) s)) s := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] using
      (raisedBlock_diff j B (X 0) ↑s).scomp s (Complex.ofRealCLM.hasDerivAt (x := s))
  have ha := linear_motion (blockGenerator j B) _ hd t
  rw [Complex.ofReal_zero,raisedBlock_origin] at ha
  exact ha.trans (linear_motion _ _ h t).symm

#print axioms XuGap.operator_exp_bound
#print axioms XuGap.raisedBlock_origin
#print axioms XuGap.blockPhase_bound
#print axioms XuGap.raisedBlock_bound
#print axioms XuGap.blockGenerator_bound
#print axioms XuGap.raisedBlock_diff
#print axioms XuGap.linear_motion
#print axioms XuGap.raisedBlock_real

end XuGap
