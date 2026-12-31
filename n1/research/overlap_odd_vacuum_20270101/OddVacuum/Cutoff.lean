import OddVacuum.Orders
import OddVacuum.Uniform

/-! The cutoff index goes to infinity at each fixed period. The exponent and the majorant can depend on the period and on the input word. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
open LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi
namespace OddVacuum

abbrev Family (tr : Trajectory) := ∀ i N : ℕ, Insertion (tr.size i N)

def PolynomialCost (tr : Trajectory) (A : Family tr) : Prop :=
  ∀ᶠ i in atTop, ∃ B, Grows tr B ∧
    ∀ᶠ N in atTop, ∀ U, totalCoeffs (A i N U) ≤ B N

def Fast (tr : Trajectory) : Prop :=
  ∀ j : ℕ, Odd j → ∀ᶠ i in atTop, OddTail tr i j

variable {tr : Trajectory} {R : Renormalization tr} {w : Word}

theorem silent_fast (h : Silent tr) : Fast tr := by
  intro j o
  filter_upwards [h j o] with i hi
  intro g _ ε p
  filter_upwards [hi] with N e
  let r := regulator tr i N
  have t : (j.factorial:ℝ) * sizeAt r j = 0 := by
    rw [sizeAt,← coeff_global r.geometry.even]
    change (globalMoment (tr.size i N) (tr.β i N) j).re = 0
    rw [e,Complex.zero_re]
  have q := (mul_eq_zero.mp t).resolve_left (by positivity)
  change |g N| * sizeAt r j < ε
  rwa [q,mul_zero]

theorem cutoff (h : Fast tr) (c : PolynomialCost tr (observed R · · w)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖remainder R i N w‖ < ε := by
  intro ε p
  obtain ⟨k,e⟩ := word_dimension w
  let d : Mark → ℕ := fun _ => k
  let j := cover (w.map d).sum
  have o : Odd j := odd_cover _
  have u : (w.map d).sum ≤ 6*j := (cover_iff o).mpr le_rfl
  filter_upwards [h j o,c] with i hi ci
  obtain ⟨B,q,t⟩ := ci
  filter_upwards [hi _ ((growth_const tr (cost j)).mul q) ε p,t,available tr i j] with N l v hN
  have x := integrated (regulator tr i N) hN.1 o hN.2 (observed_good R i N w)
    (observed_cost R i N d w e) u v
  exact lt_of_le_of_lt (x.trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) (norm_nonneg _))) l

end OddVacuum

#print axioms OddVacuum.silent_fast
#print axioms OddVacuum.cutoff
