import OddVacuum.Average

/-! Even and odd coefficients bound the entire unmarked mean. The mass, labels, lattice and vacuum divisor in these two coefficients are identical. -/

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
namespace OddVacuum

open LatticeDag.Compact

variable (r : ActualU1FiniteRegulator) {A : Insertion r.geometry.n} {d j : ℕ} {B : ℝ}

def sizeAt (r : ActualU1FiniteRegulator) (j : ℕ) : ℝ :=
  ‖(SeaDisk.relative r.geometry.n r.beta).coeff j‖

def rate (r : ActualU1FiniteRegulator) (j : ℕ) : ℝ :=
  cost j * sizeAt r j + cost (j+1) * sizeAt r (j+1)

theorem rate_nn (j : ℕ) : 0 ≤ rate r j :=
  add_nonneg (mul_nonneg (cost_pos _).le (norm_nonneg _))
    (mul_nonneg (cost_pos _).le (norm_nonneg _))

theorem Slack.lower {n : ℕ} (h : Slack n (j+1)) : Slack n j := by
  unfold Slack at *
  push_cast at h
  linarith

theorem joint (hn : EvenBox r.geometry.n) (o : Odd j) (c : Slack r.geometry.n (j+1))
    (g : A ∈ Good r.geometry.n)
    (e : ∀ U, A U ∈ room r.geometry.n d) (b : d ≤ 6*j)
    (u : ∀ U, totalCoeffs (A U) ≤ B) :
    ‖OrderedIndex.average r A‖ ≤ B * rate r j := by
  have even : Even (j+1) := by obtain ⟨l,rfl⟩ := o; exact ⟨l+1,by omega⟩
  have x := integrated r hn o c.lower g e b u
  have y := complement r hn even c g e (by omega) u
  have a := norm_add_le (OrderedIndex.average r A - bad r A) (bad r A)
  rw [sub_add_cancel] at a
  refine (a.trans (add_le_add y x)).trans_eq ?_
  unfold rate sizeAt
  ring

end OddVacuum

#print axioms OddVacuum.rate_nn
#print axioms OddVacuum.Slack.lower
#print axioms OddVacuum.joint
