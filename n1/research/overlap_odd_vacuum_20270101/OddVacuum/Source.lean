import OddVacuum.Cutoff

/-! A sufficient test for the exact signedSource field, on the map where the programme is evaluated. The bound on coefficients is taken before ordering. -/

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

open LatticeCharacter

variable {P : Programme} {o : Ordered.Fields P} {G : Set Label}

def Priced {tr : Trajectory} (R : Renormalization tr) (G : Set Label) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Fin k → Label) (f : Fin k → GoT.Test) (z : Fin k → ℂ),
    Sp f → Pure G z V → (∏ j, z j) = -1 →
      PolynomialCost tr (observed R · · (packet V f))

theorem signed (m : Late o.R0 G) (h : Fast P.tr) (b : Priced o.R0 G) :
    Relative o G := by
  apply (Relative.matched m).mpr
  intro s k hk V f z hf t u ε p
  exact (s.hp.tendsto_atTop.eventually (cutoff h (b k hk V f z hf t u) ε p)).mono
    fun _ hi => s.hc.tendsto_atTop.eventually hi

theorem signed_aligned (m : Aligned o.R0) (h : Fast P.tr) (b : Priced o.R0 G) :
    Relative o G := signed (m.late G) h b

theorem uniform_supply (m : Late o.R0 G)
    (h : ∀ j : ℕ, Odd j → ∀ᶠ i in atTop, Uniform P.tr i j)
    (b : Priced o.R0 G) : Relative o G :=
  signed m (fun j t => (h j t).mono fun _ u => of_uniform t u) b

end OddVacuum

#print axioms OddVacuum.signed
#print axioms OddVacuum.signed_aligned
#print axioms OddVacuum.uniform_supply
