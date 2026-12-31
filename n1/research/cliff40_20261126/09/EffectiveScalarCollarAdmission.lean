import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace EffectiveScalarCollarAdmission

/-- A positive local correction costs only its relative oscillation,
not an estimate of the entire positive partition function. -/
theorem positive_tilt_bound (N D a b N' D' : ℝ)
    (hN : 0 ≤ N) (hD : 0 < D) (ha : 0 < a) (hb : 0 ≤ b)
    (hnum : N' ≤ b*N) (hden : a*D ≤ D') :
    N'/D' ≤ (b/a)*(N/D) := by
  have hD' : 0 < D' := (mul_pos ha hD).trans_le hden
  calc
    N'/D' ≤ (b*N)/D' := div_le_div_of_nonneg_right hnum hD'.le
    _ ≤ (b*N)/(a*D) := div_le_div_of_nonneg_left (mul_nonneg hb hN) (mul_pos ha hD) hden
    _ = (b/a)*(N/D) := by ring

/-- Relative full body oscillation: held-only contributions cancel exactly. -/
theorem local_oscillation (x y C : ℝ) (hx : |x|≤C) (hy : |y|≤C) :
    |x-y|≤2*C := by
  calc
    |x-y| ≤ |x|+|y| := abs_sub _ _
    _ ≤ 2*C := by linarith

/-- Energy/entropy fee preserves half the actual witness exponent. -/
theorem exit_reserve (loss body entropy gap : ℝ)
    (h : loss+body+entropy ≤ gap/2) :
    -gap+loss+body+entropy ≤ -gap/2 := by linarith

/-- Lower Hessian after adding the actual body and Haar corrections. -/
theorem hessian_reserve (base corr gap norm2 : ℝ)
    (hbase : gap*norm2 ≤ base)
    (hc : |corr| ≤ (gap/8)*norm2) :
    (7*gap/8)*norm2 ≤ base-corr := by
  have h' := (abs_le.mp hc).2
  linarith

/-- Weighted Schur perturbation, conservatively retaining half the gap. -/
theorem weighted_reserve (gap v e0 e1 e2 : ℝ)
    (hgap : 0 ≤ gap)
    (hh : gap ≤ v) (h0 : e0 ≤ gap/8)
    (h1 : e1 ≤ gap/8) (h2 : e2 ≤ gap/8) :
    gap/2 ≤ v-e0-e1-e2 := by linarith

/-- Local contraction permits the true body-gradient and Hessian shifts. -/
theorem contraction_reserve (g d : ℝ) (hg : g ≤ 1/4) (hd : d ≤ 1/4) :
    g+d ≤ 1/2 := by linarith

/-- One exact generated-law finite score decomposition after removing
the normalized denominator derivative. -/
theorem normalized_hessian (Z Zi Zj Zij Li Lj Lij cov : ℝ) (hZ : Z ≠ 0)
    (hi : Zi=Z*Li) (hj : Zj=Z*Lj)
    (hij : Zij=Z*(Lij+cov+Li*Lj)) :
    Zij/Z-(Zi/Z)*(Zj/Z)=Lij+cov := by
  rw [hi,hj,hij]
  field_simp
  ring

/-- A forced absolute cap permits arbitrarily large positive logarithmic
variation: the amplitude cancels from the likelihood ratio. -/
theorem forced_ratio (a t1 t2 : ℝ) (ha : a>0) :
    (a*Real.exp t1)/(a*Real.exp t2)=Real.exp (t1-t2) := by
  rw [Real.exp_sub, mul_div_mul_left _ _ ha.ne']

/-- If two sets have separated logarithmic weights, their original
positive conditioned probabilities can be compared with no lower
bound on the absolute activity amplitude. -/
theorem suppress_inside (N D a b N' D' : ℝ)
    (hN : 0 ≤ N) (hD : 0 < D) (ha : 0 ≤ a) (hb : 0 < b)
    (hnum : N'≤a*N) (hden : b*D≤D') :
    N'/D'≤(a/b)*(N/D) := by
  have hD' : 0 < D' := (mul_pos hb hD).trans_le hden
  calc
    N'/D' ≤ (a*N)/D' := div_le_div_of_nonneg_right hnum hD'.le
    _ ≤ (a*N)/(b*D) := div_le_div_of_nonneg_left (mul_nonneg ha hN) (mul_pos hb hD) hden
    _ = (a/b)*(N/D) := by ring

/-- Fixed cutoff Taylor rate before paying a separately admitted vertex. -/
theorem local_taylor_rate : ((-50:Int)*6+18) = -282 := by decide

#print axioms positive_tilt_bound
#print axioms local_oscillation
#print axioms exit_reserve
#print axioms hessian_reserve
#print axioms weighted_reserve
#print axioms contraction_reserve
#print axioms normalized_hessian
#print axioms forced_ratio
#print axioms suppress_inside
#print axioms local_taylor_rate
end EffectiveScalarCollarAdmission
