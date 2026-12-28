import MeshCoordinate

/-!
# All weights are translates of a single smooth period-one function
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
variable [NeZero n] {m : ℕ} {s t r : ℝ}

theorem window_shift (i : ZMod n) (t : ℝ) :
    windowSum n (t-knot i) = windowSum n t := by
  apply Eq.trans _ (Equiv.sum_comp (Equiv.addLeft i) (fun j => window n (t-knot j)))
  apply sum_congr rfl
  intro j _
  obtain ⟨k,e⟩ := knot_add i j
  change window n (t-knot i-knot j) = window n (t-knot (i+j))
  rw [show t-knot i-knot j = (t-knot (i+j)) + ((-k:ℤ):ℝ) by push_cast; linarith,window_periodic]

theorem cell_period (n : ℕ) [NeZero n] (t : ℝ) (k : ℤ) :
    cellWeight n (t+k) = cellWeight n t := by
  unfold cellWeight windowSum
  rw [window_periodic]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [add_sub_right_comm,window_periodic]

theorem cell_regular (h : 2 < n) : ContDiff ℝ ∞ (cellWeight n) :=
  (window_smooth n).div (ContDiff.sum fun _ _ =>
    (window_smooth n).comp (contDiff_id.sub contDiff_const)) (fun t => (window_cover h t).ne')

theorem weight_pos (h : 2 < n) (t : ℝ) : 0 ≤ cellWeight n t :=
  div_nonneg (smoothTransition.nonneg _) (window_cover h t).le

theorem weight_total (h : 2 < n) (t : ℝ) :
    ∑ i : ZMod n, cellWeight n (t-knot i) = 1 := by
  simp only [cellWeight,window_shift,←Finset.sum_div]
  exact div_self (window_cover h _).ne'

theorem weight_support (h : 2 < n) (e : cellWeight n t ≠ 0) :
    ∃ k : ℤ, |t-(k:ℝ)| ≤ (n:ℝ)⁻¹ := by
  have hn : (2:ℝ) < n := by exact_mod_cast h
  have p : 0 < (n:ℝ)⁻¹ := inv_pos.mpr (by linarith)
  apply reduced_cos p (by rw [←one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hn)
  by_contra! b
  exact e (div_eq_zero_iff.mpr (Or.inl (smoothTransition.zero_of_nonpos (sub_nonpos.mpr b.le))))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.window_shift
#print axioms XuGap.MagneticGrid.cell_period
#print axioms XuGap.MagneticGrid.cell_regular
#print axioms XuGap.MagneticGrid.weight_pos
#print axioms XuGap.MagneticGrid.weight_total
#print axioms XuGap.MagneticGrid.weight_support
