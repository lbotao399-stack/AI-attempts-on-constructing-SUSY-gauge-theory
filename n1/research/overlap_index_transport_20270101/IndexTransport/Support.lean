import IndexTransport.Identity
import OrderedIndex.Criterion

/-! A periodic or thermal trace test with the original measure, period and selectors. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

open LatticeGap LatticeDag LatticeDag.Ordered OrderedIndex LatticeCharacter

def TraceTest (s : Fin 4 → Bool) (tr : Trajectory) (i N : ℕ) : Prop :=
  ∀ U : Config (tr.size i N), gaugeDensity (tr.β i N) U ≠ 0 →
    ∃ k : ℤ, (polarity (kernel U s)).trace = -8 * (k:ℂ)

theorem same_test (s : Fin 4 → Bool) (tr : Trajectory) (i N : ℕ) :
    TraceTest s tr i N ↔ divisible tr i N := by
  constructor
  · intro f U g
    exact (multiple (regulator tr i N) U g s).mpr (f U g)
  · intro f U g
    exact (multiple (regulator tr i N) U g s).mp (f U g)

theorem late_test (s : Fin 4 → Bool) (tr : Trajectory) :
    (∀ᶠ i in atTop, ∀ᶠ N in atTop, TraceTest s tr i N) ↔ OnSupport tr := by
  simp only [OnSupport,same_test]

variable {P : Programme} {o : Ordered.Fields P} {G : Set Label}

theorem charge (m : Late o.R0 G) {s : Fin 4 → Bool}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, TraceTest s P.tr i N) :
    ChargeTwo P G (zeroWords o) := of_support m ((late_test _ _).mp h)

theorem of_thermal (m : Late o.R0 G) (t : Fin 4)
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, TraceTest (thermal t) P.tr i N) :
    ChargeTwo P G (zeroWords o) := charge m h

end IndexTransport

#print axioms IndexTransport.same_test
#print axioms IndexTransport.late_test
#print axioms IndexTransport.charge
#print axioms IndexTransport.of_thermal
