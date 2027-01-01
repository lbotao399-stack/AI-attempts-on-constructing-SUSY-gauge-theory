import ExactContacts.BracketLimit

/-!
# A real Haar integral made entirely of one-sided determinants
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def chiralColumn (β : ℝ) (w : Point n → Point n → ℝ) (z : ℝ) (U : Config n) :=
  ∑ p : Point n, ∑ q : Point n, w p q * differenceDensity β z p q U

def chiralIntegral (β : ℝ) (w : Point n → Point n → ℝ) (z : ℝ) :=
  ∫ U, chiralColumn β w z U ∂linkMeasure n

def pairedColumn (β : ℝ) (w : Point n → Point n → ℝ) (U : Config n) :=
  ∑ p : Point n, ∑ q : Point n, w p q * linkEntry β p q U

variable (β : ℝ)

theorem chiral_integrable (w : Point n → Point n → ℝ) (z : ℝ) :
    Integrable (chiralColumn β w z) (linkMeasure n) :=
  integrable_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ =>
    (difference_integrable β z p q).const_mul _

variable (b : Geometry) (w : Point b.n → Point b.n → ℝ)

theorem paired_integrable : Integrable (pairedColumn β w) (linkMeasure b.n) := by
  letI : IsProbabilityMeasure (linkMeasure b.n) := by unfold linkMeasure; infer_instance
  refine integrable_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => ?_
  exact ((entry_continuous b β p q).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _

theorem chiral_price (a : ∀ p q, 0 ≤ w p q) :
    Bracket (chiralIntegral β w) (∫ U, pairedColumn β w U ∂linkMeasure b.n) := by
  refine Bracket.integrate (F:=chiralColumn β w) ?_ (chiral_integrable β w) (paired_integrable β b w)
  intro U
  unfold chiralColumn pairedColumn
  refine Bracket.sum (F := fun z p => ∑ q, w p q * differenceDensity β z p q U) fun p => ?_
  exact Bracket.sum (F:=fun z q => w p q * differenceDensity β z p q U) fun q =>
    (coefficient_bracket b β p q U).smul (a p q)

theorem vacuum_combination (p q : Point n) (z : ℝ) :
    (∫ U, differenceDensity β z p q U ∂linkMeasure n) =
      (∫ U, boostedDensity β z (doubleRows p q) U ∂linkMeasure n) -
      (∫ U, boostedDensity β z (singleRows p) U ∂linkMeasure n) -
      (∫ U, boostedDensity β z (singleRows q) U ∂linkMeasure n) +
      (∫ U, boostedDensity β z Fin.elim0 U ∂linkMeasure n) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have v {k : ℕ} (l : Fin k → Slot n) : Integrable (boostedDensity β z l) (linkMeasure n) :=
    (boosted_cont _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [difference_formula,← integral_sub' (v (doubleRows p q)) (v (singleRows p)),
    ← integral_sub' ((v _).sub (v _)) (v (singleRows q)),
    ← integral_add' (((v _).sub (v _)).sub (v _)) (v Fin.elim0)]
  rfl

end ExactContacts.Marked
