import FittedMoments.Three
import FittedMoments.Original

/-! A choice of mass is made once per regulator. The three probabilities are computed under the very same law. No cost estimate on that positive partition is needed. -/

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

open LatticeCharacter

variable {tr : Trajectory} {P : Programme} {o : Ordered.Fields P} {G : Set Label}

def accepts (r : ActualU1FiniteRegulator) (m : ℝ) (j : ℕ) : Prop :=
  comparison j m (atom r m 0) (atom r m j) (atom r m (j+1))

def OccupationTest (tr : Trajectory) (M : ℕ → ℕ → ℝ) : Prop :=
  ∀ j : ℕ, Odd j → ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    accepts (regulator tr i N) (M i N) j

theorem independent (r : ActualU1FiniteRegulator) (j : ℕ) {s t : ℝ} (p : 0 < s) (q : 0 < t) :
    accepts r s j ↔ accepts r t j := (three r p j).trans (three r q j).symm

theorem occupation_iff {M : ℕ → ℕ → ℝ} (a : ∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < M i N) :
    OccupationTest tr M ↔ Check tr := by
  constructor
  · intro h j q
    filter_upwards [a,h j q] with i b g
    filter_upwards [b,g] with N p e
    exact (three _ p j).mp e
  · intro h j q
    filter_upwards [a,h j q] with i b g
    filter_upwards [b,g] with N p e
    exact (three _ p j).mpr e

theorem of_occupation {M : ℕ → ℕ → ℝ} (a : ∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < M i N)
    (h : OccupationTest P.tr M) (m : Late o.R0 G) :
    ChargeTwo P G (zeroWords o) :=
  relative_iff.mp (supply (scan_of_check ((occupation_iff a).mp h)) m)

theorem one_mass (r : ActualU1FiniteRegulator) (j : ℕ) :
    adjacent r j j ≤ 1 ↔
      (atom r 1 0 + atom r 1 (j+1))^j * atom r 1 j ≤ atom r 1 0 ^ (j+1) := by
  rw [← three r zero_lt_one j,comparison,pow_succ (atom r 1 0)]
  simp only [one_pow,mul_one]

theorem projected (p : Check P.tr) (R : Renormalization P.tr) (s : Selection P.R)
    {k : ℕ} {V : Fin k → Label} {f : Fin k → GoT.Test} {z : Fin k → ℂ}
    (hf : Sp f) (e : Pure G z V) (c : (∏ a, z a) = -1) :
    Tiny fun i N => corrAO (atZero (projectMap R)) (s.p i) (s.c N) (packet V f) := by
  have v := (s.hp.tendsto_atTop.eventually
    (eventually_equal ((aligned_project R).late G) hf e c)).mono
      fun _ b => s.hc.tendsto_atTop.eventually b
  exact (OrderedIndex.tiny_iff v).mpr (selected (scan_of_check p) s (projectMap R) _)

end FittedMoments

#print axioms FittedMoments.independent
#print axioms FittedMoments.occupation_iff
#print axioms FittedMoments.of_occupation
#print axioms FittedMoments.one_mass
#print axioms FittedMoments.projected
