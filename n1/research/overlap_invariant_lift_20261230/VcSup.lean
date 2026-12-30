import AmFinal

/-!
# A scalar bound for positive forms under repeated adjoint squaring
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}


theorem bound_by_iteration {ι : Type} (f : ι → ℝ) (p M : ℝ) (x : ι) (m : ι → ι)
    (h : ∀ i, 0 ≤ f i) (hp : 0 ≤ p)
    (u : ∀ i, f i ≤ M) (d : ∀ i, f i * f i ≤ p * f (m i)) : f x ≤ p := by
  by_contra! v
  let r := f x - p
  have r₀ : 0 < r := sub_pos.mpr v
  have g : ∀ n : ℕ, f x + n * r ≤ f (m^[n] x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      let y := m^[n] x
      have a : p + r ≤ f y := by
        have b : 0 ≤ (n:ℝ) * r := by positivity
        change f x + (n:ℝ) * r ≤ f y at ih
        unfold r at *
        linarith
      have b : f y + r ≤ f (m y) := by
        have i := mul_le_mul_of_nonneg_right a (h y)
        by_cases z : p = 0
        · nlinarith [d y]
        apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hp (Ne.symm z))
        nlinarith [d y,mul_le_mul_of_nonneg_left (show p ≤ f y by linarith) r₀.le]
      rw [Function.iterate_succ_apply',Nat.cast_succ]
      change f x + ((n:ℝ)+1)*r ≤ f (m y)
      change f x + (n:ℝ)*r ≤ f y at ih
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((M-f x)/r)
  have k := (div_lt_iff₀ r₀).mp hn
  linarith [g n,u (m^[n] x)]

#print axioms VacuumCorner.bound_by_iteration
end VacuumCorner
