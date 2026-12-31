import FittedMoments.Powers

/-! The renormalization bound is uniform in the period. Majorize the coefficients before the finite sums over words and derivatives. -/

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
open OddVacuum
open LatticeDag.Symmetry LatticeDag.OneMap GoT
open scoped Matrix.L2OpNorm
namespace FittedMoments

variable {tr : Trajectory} {d i N : ℕ} {V : Label} {n : ℕ} [NeZero n] {a : ℝ}

theorem coeff_ceiling (R : Renormalization tr) (h : V ∈ Label.dim d)
    (γ : List (Fin 4)) (l : List Factor) :
    ∃ g, Grows tr g ∧ ∀ i N, ‖coeff l (R.ren i N V γ)‖ ≤ g N := by
  obtain ⟨C,c⟩ := R.ren_bound d V h γ l 1 zero_lt_one
  exact ⟨_,(growth_const tr C).mul (spacing_power tr _),c⟩

theorem raw_ceiling (R : Renormalization tr) (h : V ∈ Label.dim d)
    (γ : List (Fin 4)) :
    ∃ g, Grows tr g ∧ ∀ i N, rawCap (tr.a N) 1 d (R.ren i N V γ) ≤ g N := by
  choose g b e using coeff_ceiling R h γ
  refine ⟨_,growth_sum (allowed d)
    (fun l N => g l N * wordCap (tr.a N) 1 l) (fun l _ => (b l).mul (unit_word tr l)),?_⟩
  intro i N
  exact Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (e l i N) (wordCap_nn (tr.a_pos _) _ l)

theorem field_ceiling (R : Renormalization tr) (h : V ∈ Label.dim d) :
    ∃ g, Grows tr g ∧ ∀ i N, fieldCap R i V d (fun _ => 1) N ≤ g N := by
  choose g b e using raw_ceiling R h
  refine ⟨_,growth_sum (derivatives d) g (fun γ _ => b γ), fun i N => ?_⟩
  exact Finset.sum_le_sum fun γ _ => e γ i N

end FittedMoments

#print axioms FittedMoments.coeff_ceiling
#print axioms FittedMoments.raw_ceiling
#print axioms FittedMoments.field_ceiling
