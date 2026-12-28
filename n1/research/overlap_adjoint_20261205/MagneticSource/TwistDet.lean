import TwistRank

/-!
# A single full determinant with the physical pairing
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]
open Matrix Module Submodule
variable {U : Config n} {D B C W r : ℝ} {d : Band U B}
variable {m : ℕ} {Z : Reading d m}

def flatVolume (n : ℕ) : ℝ := (flatBase n / 2) ^ (6*n^4)

theorem flat_volume_pos (n : ℕ) [NeZero n] : 0 < flatVolume n :=
  pow_pos (half_pos (flat_base n).1) _

theorem flat_det (a : VacuumFloor d) (Z : Reading d m) :
    flatVolume n ≤ ‖Z.D.det‖ := by
  have sz : 6*n^4 = m := (flat_rank a).symm.trans (reading_size d Z)
  rw [flatVolume,sz]
  refine determinant_floor Z.D Z.L Z.R Z.inj Z.same (half_pos (flat_base n).1).le ?_
  intro v
  have hv : Z.L v ∈ occupied d.H := by rw [← Z.source]; exact LinearMap.mem_range_self _ v
  have hw : onFields (d.H+d.C₀) (Z.L v) ∈ occupied d.F := by
    rw [(band_graph d).2.1]
    exact LinearMap.mem_range_self _ _
  rw [Z.read]
  exact (mul_le_mul_of_nonneg_left (graph_gain _ _ d.hh d.hH d.hc _ hv)
    (half_pos (flat_base n).1).le).trans
      (read_lower _ _ (flat_base n).1 (flat_base n).2 (flat_opposite a) ⟨_,hw⟩)

theorem flat_ordered (a : VacuumFloor d) (o : Ordered Z) :
    m = 6*n^4 ∧ Z.D.det = (Z.D.det.re:ℂ) ∧ flatVolume n ≤ Z.D.det.re := by
  rw [reading_sign Z o,Complex.ofReal_re]
  exact ⟨(reading_size d Z).symm.trans (flat_rank a),rfl,flat_det a Z⟩

theorem flat_empty (a : VacuumFloor d) (o : Ordered Z) : markedEntry Z [] [] = Z.D.det := by
  obtain ⟨T⟩ := slope_exists (flat_inj a)
  rw [marked_factor o T [] (by simp),letters,LinearMap.id_apply,strip,LinearMap.id_apply,
    inner_self_eq_norm_sq_to_K,right_filled o]
  simp

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flat_volume_pos
#print axioms XuGap.MagneticGrid.flat_det
#print axioms XuGap.MagneticGrid.flat_ordered
#print axioms XuGap.MagneticGrid.flat_empty
