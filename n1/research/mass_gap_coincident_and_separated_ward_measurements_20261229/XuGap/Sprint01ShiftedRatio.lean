import XuGap.ActualU03WardMass948

/-!
# The original all-AP shifted readings and the exact slope defect

Every μ has both displacements. A backward displacement uses the same
seam factor as the corresponding forward edge. This is the sink-first
convention of APWard (1) and of the two-spin ratio checker.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset ActualU03WardMass948

variable {X : Type} [Fintype X]

def diff (p : Equiv.Perm X) (ε f : X → ℂ) (x : X) : ℂ :=
  (ε x * f (p x) - ε (p.symm x) * f (p.symm x)) / 2

theorem signedParts (p : Equiv.Perm X) (ε f g : X → ℂ) :
    ∑ x, f x * diff p ε g x = -∑ x, diff p ε f x * g x := by
  have fwd : ∑ x, f x * (ε x * g (p x)) = ∑ x, ε (p.symm x) * f (p.symm x) * g x := by
    rw [← Equiv.sum_comp p (fun x => ε (p.symm x) * f (p.symm x) * g x)]
    apply sum_congr rfl
    intro i _
    rw [p.symm_apply_apply]
    ring
  have bwd : ∑ x, f x * (ε (p.symm x) * g (p.symm x)) = ∑ x, ε x * f (p x) * g x := by
    rw [← Equiv.sum_comp p (fun x => f x * (ε (p.symm x) * g (p.symm x)))]
    apply sum_congr rfl
    intro i _
    rw [p.symm_apply_apply]
    ring
  simp only [diff, ← mul_div_assoc, div_mul_eq_mul_div, ← Finset.sum_div,
    mul_sub, sub_mul, sum_sub_distrib, fwd, bwd]
  ring

def shifted (p : Fin 4 → Equiv.Perm X) (ε : Fin 4 → X → ℂ)
    (a : ℂ) (f : X → ℂ) (J : Fin 4 → X → ℂ) : ℂ :=
  a^4 * ∑ μ, ∑ x, f x * diff (p μ) (ε μ) (J μ) x

/-- Replacing Δ⁰f by a∂f incurs the signed profile correction on the RHS. -/
theorem shiftedDefect (p : Fin 4 → Equiv.Perm X) (ε : Fin 4 → X → ℂ)
    (a : ℂ) (f : X → ℂ) (df J : Fin 4 → X → ℂ) :
    shifted p ε a f J + a^4 * (∑ μ, ∑ x, a * df μ x * J μ x) =
      a^4 * ∑ μ, ∑ x, (a * df μ x - diff (p μ) (ε μ) f x) * J μ x := by
  unfold shifted
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro μ _
  rw [signedParts]
  simp only [sub_mul, sum_sub_distrib]
  ring

/-- Original real ratio, with independent products. -/
def ratioSlope (c t s ds dt : ℝ) := (ds*t-s*dt)/(-c*t)

theorem ratioDerivative {c₁ c₂ s₁ s₂ τ₁ τ₂ : ℝ → ℝ} {dc₁ dc₂ ds₁ ds₂ dt₁ dt₂ : ℝ}
    (hc₁ : HasDerivAt c₁ dc₁ 0) (hc₂ : HasDerivAt c₂ dc₂ 0)
    (hs₁ : HasDerivAt s₁ ds₁ 0) (hs₂ : HasDerivAt s₂ ds₂ 0)
    (ht₁ : HasDerivAt τ₁ dt₁ 0) (ht₂ : HasDerivAt τ₂ dt₂ 0)
    (h₁ : c₁ 0 = 0) (h₂ : s₂ 0 = 0) (h₃ : τ₂ 0 = 0)
    (hc : c₂ 0 ≠ 0) (ht : τ₁ 0 ≠ 0) :
    HasDerivAt (fun m => wardMass (c₁ m) (c₂ m) (s₁ m) (s₂ m) (τ₁ m) (τ₂ m))
      (ratioSlope (c₂ 0) (τ₁ 0) (s₁ 0) ds₂ dt₂) 0 := by
  have hd := (mass_zero _ _ (s₁ 0) _ _ _ 1 h₁ h₂ h₃ hc ht zero_lt_one).1
  have h := ((hs₂.mul ht₁).sub (hs₁.mul ht₂)).div
    ((hc₁.mul ht₂).sub (hc₂.mul ht₁)) hd
  unfold wardMass ratioSlope
  convert h using 1
  simp only [Pi.sub_apply, Pi.mul_apply, h₁, h₂, h₃, zero_mul, mul_zero, zero_add, add_zero,
    zero_sub, sub_zero]
  field_simp
  ring

theorem slopeDefect (c t s ds dt : ℝ) (hc : c ≠ 0) (ht : t ≠ 0) :
    ratioSlope c t s ds dt - 2 = -(ds + (-s/t)*dt + 2*c)/c := by
  unfold ratioSlope
  field_simp
  ring

/-- Substituting s'₂ = -2c₂ - b'₂ and s₁ = -b₁.
All terms from the differentiated defect have a specified sign. -/
theorem defectForm (c t s ds dt b db : ℝ) (hc : c ≠ 0) (ht : t ≠ 0)
    (h₁ : s+b = 0) (h₂ : ds+2*c+db = 0) :
    ratioSlope c t s ds dt - 2 = (db*t - b*dt)/(c*t) := by
  rw [slopeDefect _ _ _ _ _ hc ht, eq_neg_of_add_eq_zero_left h₁,
    show ds = -2*c-db by linarith]
  field_simp
  ring

/-- A common odd reversal or common seam sign cancels, a single
cubic sign change need not. -/
theorem commonReversal (c t s ds dt : ℝ) :
    ratioSlope (-c) (-t) (-s) (-ds) (-dt) = ratioSlope c t s ds dt := by
  unfold ratioSlope
  congr 1 <;> ring

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.diff
#print axioms XuGap.Sprint01.signedParts
#print axioms XuGap.Sprint01.shifted
#print axioms XuGap.Sprint01.shiftedDefect
#print axioms XuGap.Sprint01.ratioSlope
#print axioms XuGap.Sprint01.ratioDerivative
#print axioms XuGap.Sprint01.slopeDefect
#print axioms XuGap.Sprint01.defectForm
#print axioms XuGap.Sprint01.commonReversal
