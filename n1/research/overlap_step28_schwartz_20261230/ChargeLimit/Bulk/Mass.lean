import ChargeLimit.Bulk.Slice
import ChargeLimit.FluctGluino

/-! The physical determinant may vanish at individual amplitudes. The same finite grid gives every ray an integrated lower witness. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Matrix
open VectorLoop.FiniteDet (slot)
open VectorLoop.WindowBound (slot_bound)
open ComplexLink (Patch block)
open Chart.Coordinates (vector vector_bound)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ}
  {P : Patch} {u r : ℝ} {F G H : FieldOp N}

open Fluctuation (pf)
open scoped ComplexOrder

structure Sampling where
  radius : ℝ
  pos : 0 < radius
  k : ℕ
  steps : 0 < k
  a : ℝ
  good : 0 < a
  regular : ∀ {N : ℕ+} {A : Tree.Links N}, ‖A‖ ≤ radius → Paper.Regular (Tree.lift A 1)
  lower : ∀ {N : ℕ+} {A : Tree.Links N}, ‖A‖ ≤ radius →
    a^count N ≤ ∑ j ∈ Finset.range (k * count N), pf (Tree.lift A (sample (k * count N) j))

theorem massless : Nonempty Sampling := by
  obtain ⟨r,hr,h⟩ := analytic
  obtain ⟨s,hs,he⟩ := real_segment
  obtain ⟨k,hk,b,hb,hu⟩ := nodes (Real.exp_pos (-3450))
    (by positivity : (0:ℝ) ≤ 545^12)
  refine ⟨⟨min r s,lt_min hr hs,k,hk,b,hb,?_,?_⟩⟩
  · intro N A ha
    exact he A (le_min_iff.mp ha).2 (by simp)
  intro N A ha
  obtain ⟨hh,hv⟩ := le_min_iff.mp ha
  refine (hu (count_pos N) (h (opposite N) A hh) (center _ _)).trans ?_
  refine Finset.sum_le_sum fun j hj => ?_
  have ht := Finset.mem_range.mp hj
  exact physical (opposite N) (he A hv
    ((abs_of_pos (sample_pos ht)).le.trans (sample_bounds ht).2))

lemma Sampling.nonneg (S : Sampling) (h : ‖A‖ ≤ S.radius) :
    0 ≤ pf (Tree.lift A 1) :=
  (Complex.le_def.mp (gluino_nonneg (opposite N) _ (S.regular h))).1

end ChargeLimit.Bulk
