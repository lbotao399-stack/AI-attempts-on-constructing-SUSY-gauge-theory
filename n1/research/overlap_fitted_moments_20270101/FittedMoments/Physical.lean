import FittedMoments.MassRange
import FittedMoments.Absorb
import FittedMoments.Detector

/-! The unweighted three-count comparison is sufficient at the physical measurement mass a. That measurement never replaces the zero-mass processing of the fitted word. -/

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

variable {tr : Trajectory} {M : ℕ → ℕ → ℝ}
    {P : Programme} {o : Ordered.Fields P} {G : Set Label}

theorem to_check (u : AdmissibleMass tr M) (h : ThreeOrders tr M) : Check tr := by
  obtain ⟨b,e⟩ := u
  intro j p
  let t := b*((j+1)*j+j)
  have l : Odd (j+2*t) := by obtain ⟨a,rfl⟩ := p; exact ⟨a+t,by omega⟩
  filter_upwards [e,h _ l,scaled_gain tr j t,scaled_gain tr (j+1) t] with i q w a c
  filter_upwards [q,w,a,c] with N v o r s
  obtain ⟨m,d,x,z⟩ := v
  have g := s _ m
  rw [show j+1+2*t = j+2*t+1 by omega] at g
  exact (absorb m d x z (show b*((j+1)*j+j) ≤ 2*t by unfold t; omega) (r _ m) g).trans
    ((score_iff _ m _).mp o)

theorem measurement_iff (u : AdmissibleMass tr M) :
    ThreeOrders tr M ↔ Check tr := ⟨to_check u,from_check u⟩

theorem physical_iff (tr : Trajectory) :
    ThreeOrders tr (fun _ N => tr.a N) ↔ AllPowers tr :=
  (measurement_iff (spacing_admissible tr)).trans (powers_iff tr).symm

theorem physical (m : Late o.R0 G) (h : ThreeOrders P.tr (fun _ N => P.tr.a N)) :
    ChargeTwo P G (zeroWords o) :=
  relative_iff.mp (supply (scan_of_check (to_check (spacing_admissible _) h)) m)

theorem physical_leakage (h : ThreeOrders P.tr (fun _ N => P.tr.a N)) :
    Relative o G ↔ ChargeTwo P G (leakage o.R0) :=
  leakage_iff (scan_of_check (to_check (spacing_admissible _) h))

end FittedMoments

#print axioms FittedMoments.to_check
#print axioms FittedMoments.measurement_iff
#print axioms FittedMoments.physical_iff
#print axioms FittedMoments.physical
#print axioms FittedMoments.physical_leakage
