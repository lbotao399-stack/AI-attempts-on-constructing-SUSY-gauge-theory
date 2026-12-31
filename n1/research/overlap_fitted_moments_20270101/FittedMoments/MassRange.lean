import FittedMoments.Climb

/-! One exponent describes how far the measurement mass lies above the square of the lattice spacing. It is fixed before the period. -/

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

def AdmissibleMass (tr : Trajectory) (M : ℕ → ℕ → ℝ) : Prop :=
  ∃ b : ℕ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    0 < M i N ∧ M i N ≤ 1 ∧ 1 ≤ M i N * scale tr N ^ 2 ∧
    (M i N)⁻¹ ≤ (M i N * scale tr N ^ 2)^b

def ThreeOrders (tr : Trajectory) (M : ℕ → ℕ → ℝ) : Prop :=
  ∀ j : ℕ, Odd j → ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    observedAt (regulator tr i N) (M i N) j

variable {tr : Trajectory} {M : ℕ → ℕ → ℝ}

theorem spacing_admissible (tr : Trajectory) :
    AdmissibleMass tr (fun _ N => tr.a N) := by
  refine ⟨1,Eventually.of_forall fun i => ?_⟩
  filter_upwards [tr.a_lim.eventually (gt_mem_nhds zero_lt_one),scale_ge tr 1] with N u q
  have e : tr.a N * scale tr N ^ 2 = scale tr N := by
    rw [pow_two,← mul_assoc,scale,mul_inv_cancel₀ (tr.a_pos _).ne',one_mul]
  rw [e,pow_one]
  exact ⟨tr.a_pos N,u.le,q,le_rfl⟩

theorem from_check (g : AdmissibleMass tr M) (h : Check tr) : ThreeOrders tr M := by
  obtain ⟨b,p⟩ := g
  intro j o
  filter_upwards [p,h j o] with i u v
  filter_upwards [u,v] with N a q
  exact (score_iff _ a.1 j).mpr ((score_le _ a.1.le a.2.1 _).trans q)

end FittedMoments

#print axioms FittedMoments.spacing_admissible
#print axioms FittedMoments.from_check
