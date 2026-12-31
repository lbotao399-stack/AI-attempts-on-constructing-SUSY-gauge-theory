import FittedMoments.Budget

/-! Additive budgets preserve the field-dependent coefficients, with the larger dimension used for both summands. -/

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

variable {r : ActualU1FiniteRegulator} {d e j : ℕ} {B C : ℝ} {A F : Insertion r.geometry.n}

theorem Budget.add (p : Budget r d B A) (q : Budget r d C F) :
    Budget r d (B+C) (A+F) :=
  ⟨add_nonneg p.pos q.pos,Submodule.add_mem _ p.good q.good,
    fun U => Submodule.add_mem _ (p.mem U) (q.mem U),
    fun U => (weighted_add _ _ _).trans (add_le_add (p.bound U) (q.bound U))⟩

theorem Budget.sub (p : Budget r d B A) (q : Budget r d C F) :
    Budget r d (B+C) (A-F) :=
  ⟨add_nonneg p.pos q.pos,Submodule.sub_mem _ p.good q.good,
    fun U => Submodule.sub_mem _ (p.mem U) (q.mem U),
    fun U => (weighted_sub _ _ _).trans (add_le_add (p.bound U) (q.bound U))⟩

theorem Budget.scalar (p : Budget r d B A) {z : ℂ} (u : ‖z‖ ≤ C) :
    Budget r d (C*B) (z • A) := by
  refine ⟨mul_nonneg ((norm_nonneg z).trans u) p.pos,Submodule.smul_mem _ z p.good,
    fun U => Submodule.smul_mem _ z (p.mem U),?_⟩
  intro U
  rw [Pi.smul_apply,weighted_scale]
  exact mul_le_mul u (p.bound U) (weighted_pos _ _) ((norm_nonneg z).trans u)

theorem Budget.total (p : Budget r d B A) (U : r.gaugeConfig) :
    totalCoeffs (A U) ≤ B := by rw [total_is_weight]; exact p.bound U

end FittedMoments

#print axioms FittedMoments.Budget.add
#print axioms FittedMoments.Budget.sub
#print axioms FittedMoments.Budget.scalar
#print axioms FittedMoments.Budget.total
