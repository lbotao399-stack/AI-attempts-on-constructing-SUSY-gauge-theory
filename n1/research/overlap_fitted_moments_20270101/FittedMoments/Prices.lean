import FittedMoments.Diagonal
import SeaDisk.FromReference

/-! The scalar criterion follows from rapid odd coefficients and fixed-order bounds on the even ones. A positive reference supplies those bounds but is optional. -/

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

variable {tr : Trajectory} {i j k l : ℕ}

def EvenGrowth (tr : Trajectory) : Prop :=
  ∀ k : ℕ, Even k → ∀ᶠ i in atTop, Grows tr (fun N => sizeAt (regulator tr i N) k)

theorem of_even_growth (q : EvenGrowth tr) (p : Fast tr) : Diagonal tr := by
  intro j o
  have e : Even (j+1) := by obtain ⟨k,rfl⟩ := o; exact ⟨k+1,by omega⟩
  filter_upwards [p j o,q (j+1) e] with i t u
  exact swift_times t (((growth_const tr 1).add u).pow j)
    (fun _ => pow_nonneg (add_nonneg zero_le_one (size_nn _ _)) _)

theorem fast_iff (q : EvenGrowth tr) : Diagonal tr ↔ Fast tr :=
  ⟨fast,of_even_growth q⟩

theorem of_global (h : GlobalBound tr i) (j : ℕ) :
    Grows tr (fun N => sizeAt (regulator tr i N) j) := by
  obtain ⟨b,g⟩ := h
  refine ((growth_scale tr).pow b |>.pow j).mono ?_
  filter_upwards [g] with N a
  refine ⟨size_nn _ _,?_⟩
  change ‖(SeaDisk.relative (tr.size i N) (tr.β i N)).coeff j‖ ≤ _
  by_cases p : j ≤ pairCount (tr.size i N)
  · exact (global_upper (tr.lattice i N).even _ j _).mp (a j p)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    ((relative_bound_degree _ _).trans_lt (lt_of_not_ge p)),norm_zero]
  exact pow_nonneg (pow_nonneg (scale_pos _ _).le _) _

theorem even_of_reference (q : ∀ᶠ i in atTop, ∃ M, Reference tr i M) :
    EvenGrowth tr := by
  intro j _
  filter_upwards [q] with i e
  exact of_global (global_bound e.choose_spec) j

theorem reference_iff (q : ∀ᶠ i in atTop, ∃ M, Reference tr i M) :
    Pairs tr ↔ Fast tr := (pairs_iff _).trans (fast_iff (even_of_reference q))

end FittedMoments

#print axioms FittedMoments.of_even_growth
#print axioms FittedMoments.fast_iff
#print axioms FittedMoments.of_global
#print axioms FittedMoments.even_of_reference
#print axioms FittedMoments.reference_iff
