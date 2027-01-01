import Mathlib

/-! A real momentum parameter and complex coefficient. Compute the Taylor factors at zero without complex analyticity. -/

namespace TargetPlaneJets
noncomputable section
open scoped ContDiff
open Finset
def monomial (k : ℕ) : ℝ → ℂ := fun s => (s:ℂ)^k

theorem monomial_regular (k i : ℕ) : ContDiff ℝ i (monomial k) :=
  Complex.ofRealCLM.contDiff.pow k

theorem monomial_at_zero (k i : ℕ) :
    iteratedDeriv i (monomial k) (0:ℝ) = if i = k then (k.factorial:ℂ) else 0 := by
  let f : ℝ → ℝ := fun s => s^k
  have h : ContDiff ℝ i f := contDiff_id.pow k
  have e : monomial k = Complex.ofRealCLM ∘ f := by
    funext s
    simp [monomial,f]
  rw [e,iteratedDeriv_eq_iteratedFDeriv,
    Complex.ofRealCLM.iteratedFDeriv_comp_left h.contDiffAt le_rfl]
  change ((iteratedFDeriv ℝ i f 0 (fun _ => 1):ℝ):ℂ) = _
  rw [← iteratedDeriv_eq_iteratedFDeriv]
  unfold f
  rw [iteratedDeriv_pow]
  rcases lt_trichotomy i k with u|rfl|u
  · simp [u.ne,zero_pow (Nat.sub_ne_zero_of_lt u)]
  · simp [Nat.descFactorial_self]
  · simp [u.ne',Nat.descFactorial_eq_zero_iff_lt.mpr u]

theorem factorial_ratio (i k : ℕ) (h : k ≤ i) (x : ℂ) :
    (i.choose k:ℂ) * (k.factorial:ℂ) * x / (i.factorial:ℂ) =
      x / ((i-k).factorial:ℂ) := by
  apply (div_eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero i)
    (by exact_mod_cast Nat.factorial_ne_zero (i-k))).mpr
  rw [← Nat.choose_mul_factorial_mul_factorial h]
  push_cast
  ring

end
end TargetPlaneJets

#print axioms TargetPlaneJets.monomial
#print axioms TargetPlaneJets.monomial_regular
#print axioms TargetPlaneJets.monomial_at_zero
#print axioms TargetPlaneJets.factorial_ratio
