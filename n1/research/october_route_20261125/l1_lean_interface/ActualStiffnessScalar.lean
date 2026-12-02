import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ActualStiffnessScalar

/-- A weighted two-term Cauchy bound, with the actual cost constant p. -/
theorem curl_bound (d a b C K p : ℝ)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hp : 0 < p) (h : d ≤ C*a+K*b) :
    d^2 ≤ (C^2+K^2/p)*(a^2+p*b^2) := by
  have hs : 0 ≤ C*a+K*b := by positivity
  have hh := mul_self_le_mul_self hd h
  have hdiff : 0 ≤ (C^2+K^2/p)*(a^2+p*b^2)-(C*a+K*b)^2 := by
    have hf : (C^2+K^2/p)*(a^2+p*b^2)-(C*a+K*b)^2 =
        (p*C*b-K*a)^2/p := by field_simp [hp.ne']; ring
    rw [hf]
    positivity
  nlinarith only [hh,hdiff]

theorem energy_lower (d energy C K p : ℝ)
    (hp : 0 < p) (hK : 0 < K)
    (h : d^2 ≤ (C^2+K^2/p)*energy) :
    d^2/(C^2+K^2/p) ≤ energy := by
  have hden : 0 < C^2+K^2/p := by positivity
  exact (div_le_iff₀ hden).mpr (by nlinarith only [h])

theorem energy_strict (d energy C K p : ℝ)
    (hd : 0 < d) (hp : 0 < p) (hK : 0 < K)
    (h : d^2 ≤ (C^2+K^2/p)*energy) :
    0 < energy := by
  have h1 := energy_lower d energy C K p hp hK h
  have hh : 0 < d^2/(C^2+K^2/p) := by positivity
  exact hh.trans_le h1

/-- Scalar completion of the Schur quadratic, not a model-specific saddle theorem. -/
theorem schur_complete (H b c x : ℝ) (hH : 0 < H) :
    H*x^2-2*b*x+c = c-b^2/H+H*(x-b/H)^2 := by
  field_simp [hH.ne']; ring

theorem schur_minimum (H b c x : ℝ) (hH : 0 < H) :
    c-b^2/H ≤ H*x^2-2*b*x+c := by
  rw [schur_complete H b c x hH]
  have h : 0 ≤ H*(x-b/H)^2 := by positivity
  linarith

theorem derivative_cancellation (c M : ℝ) :
    c-0-2*M+M=c-M := by ring

theorem positive_gain_from_error (k derivative : ℝ) (hk : 0 < k)
    (herr : |derivative-k| ≤ k/2) : 0 < k/2 ∧ k/2 ≤ derivative := by
  have h := (abs_le.mp herr).1
  constructor <;> linarith

#print axioms curl_bound
#print axioms energy_lower
#print axioms energy_strict
#print axioms schur_complete
#print axioms schur_minimum
#print axioms derivative_cancellation
#print axioms positive_gain_from_error
end ActualStiffnessScalar
