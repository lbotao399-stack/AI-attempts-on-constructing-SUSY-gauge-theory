import Paper.Step24

/-!
# Wick factors in the bilinear contact and both supercurrent tensors

Indices and phases are those of `Paper.Target`. The field-strength insertion
carries `timeFactor`; the free vector index of the current does not. These are
identities of coefficients and smeared operators. They use no limiting Ward
identity, no choice of the two current coefficients and no SUSY hypothesis.
-/

namespace Paper.WickBridge
open Matrix Complex
open scoped SchwartzMap
noncomputable section

private lemma flips (μ : Fin 4) :
    gamma μ * gammaFive = -(gammaFive * gamma μ) := by
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [gamma, gammaFive, Matrix.mul_apply, Fin.sum_univ_four]

private lemma commutes (ρ σ : Fin 4) (u : Bool) :
    gamma ρ * gamma σ * half u = half u * (gamma ρ * gamma σ) := by
  have h : gamma ρ * gamma σ * gammaFive = gammaFive * (gamma ρ * gamma σ) := by
    rw [Matrix.mul_assoc, flips σ, mul_neg, ← Matrix.mul_assoc, flips ρ,
      neg_mul, neg_neg, Matrix.mul_assoc]
  unfold half
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, one_mul,
    Matrix.mul_smul, Matrix.smul_mul, h]

private lemma upper (M : Matrix (Fin 4) (Fin 4) ℂ) (α : Fin 2) (s : Fin 4) (u : Bool) :
    (half u * M) (Fin.castAdd 2 α) s = if u then M (Fin.castAdd 2 α) s else 0 := by
  fin_cases α
  · change (half u * M) 0 s = if u then M 0 s else 0
    cases u <;> simp [half, gammaFive, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    ring
  · change (half u * M) 1 s = if u then M 1 s else 0
    cases u <;> simp [half, gammaFive, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    ring

-- For each contracted index the field phase times the Euclidean gamma
-- matrix is -i times the Minkowski gamma matrix. The pair contributes -1.
private lemma pair (ρ σ s : Fin 4) :
    timeFactor (.strength ρ σ s) • (gamma ρ * gamma σ) =
      -(diracGamma ρ * diracGamma σ) := by
  by_cases hr : ρ = 3 <;> by_cases hs : σ = 3 <;>
    simp [timeFactor, diracGamma, hr, hs, smul_smul]

/-- The minus sign in `variation_bilinear` cancels the Wick sign of the two
contracted indices. The upper components select just the plus bilinear. -/
theorem bilinear_coefficient (ρ σ s : Fin 4) (α : Fin 2) (u : Bool) :
    -timeFactor (.strength ρ σ s) *
      (gamma ρ * gamma σ * half u) (Fin.castAdd 2 α) s =
    if u then (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) s else 0 := by
  rw [commutes, upper]
  cases u
  · simp
  · have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M (Fin.castAdd 2 α) s)
      (pair ρ σ s)
    simpa [Matrix.smul_apply] using congrArg Neg.neg h

/-- Already at finite cutoff the upper components annihilate the minus
bilinear pointwise, including the subtraction in `latticeField`. -/
theorem variation_minus {N : ℕ+} (β : ℝ) (x : Lattice N) (α : Fin 2)
    (U : GaugeField (N*2)) :
    variation β x (Fin.castAdd 2 α) (fun V => latticeField x V (.bilinear false)) U = 0 := by
  rw [variation_bilinear]
  simp [commutes, upper]

/-- The two possible gamma orderings have the same factor from the free
vector index. It is -1 for the time component and +i for a spatial component. -/
theorem current_coefficient (z y : ℂ) (ρ σ μ s : Fin 4) :
    timeFactor (.strength ρ σ s) •
      (z • (gamma ρ * gamma σ * gamma μ) + y • (gamma μ * gamma ρ * gamma σ)) =
    (if μ = 3 then -1 else I : ℂ) •
      (z • (diracGamma ρ * diracGamma σ * diracGamma μ) +
       y • (diracGamma μ * diracGamma ρ * diracGamma σ)) := by
  have single : gamma μ = -((if μ = 3 then -1 else I : ℂ) • diracGamma μ) := by
    by_cases h : μ = 3 <;> simp [diracGamma, h, smul_smul]
  let t := timeFactor (.strength ρ σ s)
  let p : ℂ := if μ = 3 then -1 else I
  calc
    _ = z • ((t • (gamma ρ * gamma σ)) * gamma μ) +
        y • (gamma μ * (t • (gamma ρ * gamma σ))) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_add, Matrix.mul_assoc (gamma μ)]
      exact congrArg₂ (· + ·) (smul_comm t z _) (smul_comm t y _)
    _ = _ := by
      dsimp only [t]
      rw [pair, single, neg_mul_neg, neg_mul_neg, Matrix.mul_smul, Matrix.smul_mul,
        smul_add, Matrix.mul_assoc (diracGamma μ)]
      exact congrArg₂ (· + ·) (smul_comm z p _) (smul_comm y p _)

/-- The full sum with the Euclidean coefficients and each continued field is
the specified multiple of the actual target supercurrent on its common domain. -/
theorem supercurrent (T : QuantumTheory) (z y : ℂ) (μ α : Fin 4) (f : 𝓢(Space,ℂ)) :
    (∑ ρ, ∑ σ, ∑ s,
      (z • (gamma ρ * gamma σ * gamma μ) + y • (gamma μ * gamma ρ * gamma σ)) α s •
        (timeFactor (.strength ρ σ s) • T.field (.strength ρ σ s) f)) =
    (if μ = 3 then -1 else I : ℂ) • T.supercurrent z y μ α f := by
  simp only [QuantumTheory.supercurrent, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
    Finset.sum_congr rfl fun s _ => ?_
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M α s)
    (current_coefficient z y ρ σ μ s)
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  rw [smul_smul, smul_smul, mul_comm _ (timeFactor _)]
  exact congrArg (fun c : ℂ => c • T.field (.strength ρ σ s) f) h

end
end Paper.WickBridge
