import ChargeLimit.NearRay.Physical
import ChargeLimit.Bulk.Angles

/-! One common grid for the whole angle cube. The lower bound is valid relative to the free vacuum including the full antiperiodic cost. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open Matrix
open ComplexLink (Patch block)
open FlatCost (Budget scaled)
open Bulk (count)
open Chart.Coordinates (vector vector_bound)
open scoped NNReal
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ} {P : Patch} {r d : ℝ}
open FlatDet (reference vacuum)
variable {D n j : ℕ} {t : ℝ} {V : GaugeField N}

open Fluctuation (pf)
open LocalHaar (Space put)
open Haar (Edge)

lemma angle (hd : 0 < D) (hj : j < n) : |turn D n j| ≤ 1 := by
  rw [abs_of_nonneg (le_trans (by norm_num) (half hd hj))]
  exact (bounds hd hj).2

theorem point (H : Disk) (cut : Lattice N) (hd : 0 < D) (ha : ‖A‖ ≤ r) (hr : r ≤ H.radius) :
    ∃ j, j < steps H N r ∧ reference cut 0 ≤ factor D (steps H N r) *
      vacuum cut (Tree.lift A (turn D (steps H N r) j)) 0 := by
  obtain ⟨j,hj,hf⟩ := good H cut hd ha hr
  exact ⟨j,hj,transfer hd (H.regular (ha.trans hr) (angle hd hj)) hf⟩

theorem grid (H : Disk) (hd : 0 < D) {X : Space (Edge N)} (hx : ‖X‖ ≤ r) (hr : r ≤ H.radius) :
    reference (opposite N) 0 ≤ factor D (steps H N r) *
      ∑ j ∈ Finset.range (steps H N r), pf (put (turn D (steps H N r) j • X)) := by
  have ha := (Bulk.angles_norm X).trans hx
  obtain ⟨j,hj,hf⟩ := point H (opposite N) hd ha hr
  have he (k : ℕ) (hk : k < steps H N r) :
      pf (put (turn D (steps H N r) k • X)) =
        vacuum (opposite N) (Tree.lift (Bulk.angles X) (turn D (steps H N r) k)) 0 := by
    rw [pf,Bulk.scale_angles,real_norm _ (H.regular (ha.trans hr) (angle hd hk))]
  refine hf.trans (mul_le_mul_of_nonneg_left ?_ (factor_pos hd _).le)
  rw [← he _ hj]
  exact Finset.single_le_sum (f:=fun k => pf (put (turn D (steps H N r) k • X)))
    (fun k hk => by rw [he k (Finset.mem_range.mp hk)]; exact FlatDet.vacuum_nn ..)
    (Finset.mem_range.mpr hj)

end ChargeLimit.NearRay
