import SeaDisk.Unmarked
import BoundaryWords.OneSite

/-! The first contact coefficient is a single chiral point insertion at zero bare mass, with the original normalization. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}
open LatticeDag.Symmetry LatticeGap.Xi LatticeDag.ChargeWitness

theorem contracted_one (n : ℕ) [NeZero n] :
    contracted n 1 = (2:ℂ)⁻¹ • allPairs n := by
  simp only [contracted,pow_one,bilinear,map_smul,allPairs,BoundaryWords.sitePair,Slot,
    Fintype.sum_prod_type,map_sum]

theorem first_pair (he : Even n) (h : 0 < a) (β : ℝ) :
    globalMoment n β 1 =
      (((n:ℝ)^4 * (2*a^3 * (pointValue a β 0 (0:Site n) plusRaw).re) : ℝ):ℂ) := by
  rw [globalMoment,contracted_one]
  change LatticeGap.expect β 0 ((2:ℂ)⁻¹ • (fun _ : Config n => allPairs n)) = _
  rw [expect_smul,expect_all he h]
  push_cast
  ring

theorem first_bare (tr : Trajectory) (i N : ℕ) :
    (globalMoment (tr.size i N) (tr.β i N) 1).re =
      (tr.size i N:ℝ)^4 * (2*tr.a N^3 * barePlus tr i N 0) := by
  rw [first_pair (tr.lattice i N).even (tr.a_pos N),Complex.ofReal_re,barePlus]

#print axioms SeaDisk.contracted_one
#print axioms SeaDisk.first_pair
#print axioms SeaDisk.first_bare

end SeaDisk
end
