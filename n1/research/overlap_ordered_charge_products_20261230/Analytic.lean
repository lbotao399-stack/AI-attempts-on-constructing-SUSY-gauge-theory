import FromSpan
import ChargeEnergy

/-!
# Reduction to the test estimates and the localized single-field rule

The global theory can supply the fixed-label and energy estimates. The
time profiles and their vacuum bounds are additional data, not fields
of the theory structure.
-/
noncomputable section
open GoT
open scoped ContDiff InnerProductSpace
namespace LocalCharge
variable {T : Theory}
variable {p : ℝ} {R : ℕ → ℝ} {g : ℕ → Test}

structure ProfileData (T : Theory) (p : ℝ) (R : ℕ → ℝ) (g : ℕ → Test) : Prop where
  schedule : Schedule p R
  support : ∀ n, HasCompactSupport (g n)
  inside : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, InDiamond (C * (1 + R n)) (g n)
  localize : ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (q : Row) n (V : T.L) (u : Test) (ρ : ℝ),
    HasCompactSupport u → InDiamond ρ u → 2 * ρ + τ < R n →
    localized T g q n * T.field V u - T.field (T.par V) u * localized T g q n =
      T.field (vary T q V) u
  vacuum : ∀ q k, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    (graph T).p k (localized T g q n T.Ω) ≤ C * weight p (R n)
  tests : TestCost p R g

theorem single_of_sym (h : SYM T) (d : ProfileData T p R g) : SingleData T p R g := by
  refine ⟨d.schedule.exponent, d.schedule.start, d.schedule.next, d.support,
    d.inside, d.localize, d.vacuum, d.tests, h.field_bound, h.charge_vacuum, h.variation, ?_⟩
  exact fun q k => ⟨k+1,Real.sqrt T.a,Real.sqrt_nonneg _,global_energy h q k⟩

theorem data_inputs (h : SYM T) (d : ProfileData T p R g) : Inputs T p R g :=
  from_single (single_of_sym h d)

#print axioms LocalCharge.ProfileData
#print axioms LocalCharge.single_of_sym
#print axioms LocalCharge.data_inputs
end LocalCharge
