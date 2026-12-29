import VisibleModes.VisibleRead

/-! The ordinary comparison coefficient carries its original pair
order without the scalar (1-m) per line. The strict cut includes
the original zero block whenever b is positive. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {J : Type} {n : ℕ} (s : ActualU1ResidualStage)
    (U : s.reference.gaugeConfig) (hu : gaugeDensity s.reference.beta U ≠ 0)
    (hr : 0 < s.rho)
    (X : Matrix (Fin n) s.reference.slots ℂ) (B : Matrix J s.reference.slots ℂ)
local notation "R" => s.reference
local notation "A" => s.reference.spacing


def visible_low (b : ℝ) :=
  visible_read s U X ((heights R U).filter fun t => Real.sqrt t < A*b)

def visible_full := visible_read s U X (heights R U)

include hu hr in
theorem visible_binding (S : Finset ℝ) :
    visible_center s U X (visible_sum s U S) =
      ((1-s.mass:ℝ):ℂ)^(n/2) * visible_read s U X S := by
  have ne : vacuum U s.mass ≠ 0 := by
    have p := vacuum_positive s.reference.beta U s.reference.geometry.even hu s.mass
      (residual_mass_pos s hr)
    intro z
    rw [z,Complex.zero_re] at p
    exact lt_irrefl _ p
  rw [visible_center,visible_exact s U hu hr, mul_div_cancel_left₀ _ ne]

include hu hr in
theorem visible_unfiltered :
    sea_source U s.mass false (blade X.row) / vacuum U s.mass =
      ((1-s.mass:ℝ):ℂ)^(n/2) * visible_full s U X := by
  have e := visible_binding s U hu hr X (heights R U)
  rw [visible_sum,(heights_resolve R hu).2,visible_center_whole] at e
  exact e

include hu hr in
theorem visible_low_defect (h1 : s.mass < 1) (b : ℝ) (hw : visible_low s U X b ≠ 0) :
    n ≤ B.rank + visible_rank X (visible_cut s U b) B := by
  apply visible_center_defect
  have ne : ((1-s.mass:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr h1).ne'
  change visible_center s U X (visible_sum s U ((heights R U).filter
    fun t => Real.sqrt t < A*b)) ≠ 0
  rw [visible_binding s U hu hr]
  exact mul_ne_zero (pow_ne_zero _ ne) hw

include hu hr in
theorem visible_massive_hit (h1 : s.mass < 1) (b : ℝ) (hw : visible_low s U X b ≠ 0)
    {j : ℕ} (hj : B.rank + j ≤ n) :
    j ≤ visible_rank X (visible_cut s U b) B ∧
    j ≤ finrank ℂ (LinearMap.range (visible_cut s U b).mulVecLin ⊓
      LinearMap.ker B.mulVecLin : Submodule ℂ (s.reference.slots → ℂ)) ∧
    ∀ x ∈ LinearMap.range (visible_cut s U b).mulVecLin, x ≠ 0 →
      rowPower (overlap U *ᵥ x) < (A*b)^2 * rowPower x := by
  have e := Nat.le_of_add_le_add_left (hj.trans (visible_low_defect s U hu hr X B h1 b hw))
  exact ⟨e,e.trans (visible_hidden X _ B),visible_strict s U hu b⟩

#print axioms XuGap.visible_low
#print axioms XuGap.visible_full
#print axioms XuGap.visible_binding
#print axioms XuGap.visible_unfiltered
#print axioms XuGap.visible_low_defect
#print axioms XuGap.visible_massive_hit
end XuGap
