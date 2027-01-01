import FittedMoments.Finite

/-! One adjacent pair per word suffices. Its index can be chosen after the period and before the cutoff. No simultaneous bound over all Taylor orders is used. -/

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
namespace FittedMoments

def Pairs (tr : Trajectory) : Prop :=
  ∀ k b : ℕ, ∀ᶠ i in atTop, ∃ j : ℕ, Odd j ∧ b ≤ 6*j ∧
    Swift tr (fun N => mixed (regulator tr i N) j k)

variable {tr : Trajectory} {P : Programme} {o : Ordered.Fields P} {G : Set Label}

theorem original (h : Pairs tr) (R : Renormalization tr) (w : Word) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖remainder R i N w‖ < ε := by
  obtain ⟨d,e⟩ := word_dimension w
  intro ε p
  filter_upwards [h w.length (w.length*d)] with i q
  obtain ⟨j,a,b,t⟩ := q
  filter_upwards [t _ (bill_growth R i j w e) ε p,available tr i (j+1)] with N v c
  exact lt_of_le_of_lt ((finite R i N w e b ⟨c.1,a,c.2⟩).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (mixed_nn _ _ _))) v

theorem actual (m : Late o.R0 G) (h : Pairs P.tr) : Relative o G := by
  apply (Relative.matched m).mpr
  intro s k _ V f _ _ _ _ ε p
  exact (s.hp.tendsto_atTop.eventually (original h o.R0 (packet V f) ε p)).mono
    fun _ hi => s.hc.tendsto_atTop.eventually hi

theorem aligned (m : Aligned o.R0) (h : Pairs P.tr) : Relative o G :=
  actual (m.late G) h

end FittedMoments

#print axioms FittedMoments.original
#print axioms FittedMoments.actual
#print axioms FittedMoments.aligned
