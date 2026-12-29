import VisibleModes.VisibleStrict

/-! Read the low word directly on the original exterior algebra.
This proof of the row rank works for any linear functional on it. -/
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


theorem visible_blade_inverse {I : Type} [Fintype I]
    (Y : Matrix (Fin n) I ℂ) (E : Matrix I I ℂ)
    (f : Ket I) (hn : f (blade (Y * E).row) ≠ 0) :
    ∃ T : Matrix I (Fin n) ℂ, Y * T = 1 ∧
      LinearMap.range T.mulVecLin ≤ LinearMap.range E.mulVecLin := by
  have li : LinearIndependent ℂ (Y*E).row := by
    by_contra h
    have z : blade (Y*E).row = 0 :=
      (ExteriorAlgebra.ιMulti ℂ n).map_linearDependent _ h
    exact hn (by rw [z,map_zero])
  have onto : Function.Surjective (Y*E).mulVec := by
    apply (LinearMap.range_eq_top (f := (Y*E).mulVecLin)).mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    change (Y*E).rank = _
    rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card li]
  obtain ⟨M,hm⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  refine ⟨E*M,by rw [← Matrix.mul_assoc,hm],?_⟩
  rw [Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

def visible_center (E : Op s.reference.geometry.n) :=
  sea_source U s.mass false (blade (X * E).row) / vacuum U s.mass

theorem visible_center_defect (b : ℝ) (hw : visible_center s U X (visible_cut s U b) ≠ 0) :
    n ≤ B.rank + visible_rank X (visible_cut s U b) B := by
  obtain ⟨T,hT,he⟩ := visible_blade_inverse X (visible_cut s U b) (sea_source U s.mass false)
    (fun z => hw (by rw [visible_center,z,zero_div]))
  exact visible_of_right X _ B T hT he

theorem visible_center_whole :
    visible_center s U X 1 = sea_source U s.mass false (blade X.row) / vacuum U s.mass := by
  rw [visible_center,Matrix.mul_one]

#print axioms XuGap.visible_blade_inverse
#print axioms XuGap.visible_center
#print axioms XuGap.visible_center_defect
#print axioms XuGap.visible_center_whole
end XuGap
