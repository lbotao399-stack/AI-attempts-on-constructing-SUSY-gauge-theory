import OddVacuum.Support
import SeaDisk.FullSupport
import SeaDisk.WindowParity

/-! The normalized sea coefficient vanishes exactly when the corresponding bounded band is absent. Pointwise and almost-everywhere statements coincide. -/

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
namespace OddVacuum

variable (r : ActualU1FiniteRegulator) {j : ℕ}

def Quiet (r : ActualU1FiniteRegulator) (b : ℕ) (U : r.gaugeConfig) : Prop :=
  gaugeDensity r.beta U ≠ 0 → modeCount r U ≤ b → (4 : ℤ) ∣ indexValue r U

theorem weight_zero (hn : EvenBox r.geometry.n) (o : Odd j)
    (c : (j:ℝ) ≤ capacity r.geometry.n) (U : r.gaugeConfig) :
    globalWeight r.beta U j = 0 ↔ Quiet r (2*j) U := by
  have e := local_support r U hn o c
  constructor
  · intro h a u
    by_contra b
    exact e.mpr ⟨a,u,b⟩ h
  · intro g
    by_contra h
    obtain ⟨a,u,b⟩ := e.mp h
    exact b (g a u)

theorem at_every (hn : EvenBox r.geometry.n) (o : Odd j)
    (c : (j:ℝ) ≤ capacity r.geometry.n) :
    globalMoment r.geometry.n r.beta j = 0 ↔ ∀ U, Quiet r (2*j) U := by
  rw [order_zero r.geometry.even (every_denominator r.geometry.even r.beta)]
  exact forall_congr' (weight_zero r hn o c)

theorem almost (hn : EvenBox r.geometry.n) (o : Odd j)
    (c : (j:ℝ) ≤ capacity r.geometry.n) :
    globalMoment r.geometry.n r.beta j = 0 ↔
      ∀ᵐ U ∂linkMeasure r.geometry.n, Quiet r (2*j) U := by
  rw [order_ae r.geometry.even (every_denominator r.geometry.even r.beta)]
  exact eventually_congr (Eventually.of_forall (weight_zero r hn o c))

end OddVacuum

#print axioms OddVacuum.weight_zero
#print axioms OddVacuum.at_every
#print axioms OddVacuum.almost
