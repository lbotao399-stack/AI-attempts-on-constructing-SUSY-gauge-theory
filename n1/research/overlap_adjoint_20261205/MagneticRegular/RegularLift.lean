import RegularLattice
import RegularInteger

/-!
# Extend unit cell columns to the entire cover with the original adjoint transitions
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability
open Metric
variable {k l : Shift} {K L : Set Vec}

def seamExtension (u : Vec → Fiber) (x : Vec) :=
  fiberAct (twistRead (tileIndex x) (tilePoint x)) (u (tilePoint x))

theorem seam_extension_shift (k : Shift) (u : Vec → Fiber) (x : Vec) :
    seamExtension u (shiftVec k x) = fiberAct (twistRead k x) (seamExtension u x) := by
  simp only [seamExtension,(tile_shift k x).1,(tile_shift k x).2]
  rw [add_comm (tileIndex x),←twist_product,tile_recover]

theorem seam_extension_base (u : Vec → Fiber) {x : Vec} (h : x ∈ unitCell) :
    seamExtension u x = u x := by
  rw [seamExtension,tile_index_zero.mpr h,twist_zero,fiber_one,tile_base h]

theorem translated_base (k : Shift) (u : Vec → Fiber) :
    ∀ᵐ x ∂unitMeasure, seamExtension u (shiftVec k x) = fiberAct (twistRead k x) (u x) := by
  have p : ∀ᵐ x ∂unitMeasure, x ∈ unitCell :=
    ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico))
  filter_upwards [p] with x h
  rw [seam_extension_shift,seam_extension_base u h]

theorem extension_unit (u : Vec → Fiber) : seamExtension u =ᵐ[unitMeasure] u := by
  have p : ∀ᵐ x ∂unitMeasure, x ∈ unitCell :=
    ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico))
  exact p.mono fun _ h => seam_extension_base u h

open scoped Matrix.L2OpNorm

theorem change_color (k : Shift) :
    Continuous (fun w : Vec × Fiber => fiberAct (twistRead k w.1) w.2) := by
  have h : ContDiff ℝ ∞ (fun x : Vec => XuGap.NativePTransitions947.theta (winding k)
      (reflected x)) := by
    unfold XuGap.NativePTransitions947.theta
    exact contDiff_const.mul ((contDiff_const.mul ((contDiff_apply ℝ ℝ 1).comp
      regular_reflection)).add (contDiff_const.mul ((contDiff_apply ℝ ℝ 3).comp
        regular_reflection)))
  simp_rw [←physical_rotation]
  exact (regular_rotate (regular_diagonal.comp (h.comp contDiff_fst)) contDiff_snd).continuous

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.seam_extension_shift
#print axioms XuGap.MagneticGrid.seam_extension_base
#print axioms XuGap.MagneticGrid.translated_base
#print axioms XuGap.MagneticGrid.extension_unit
#print axioms XuGap.MagneticGrid.change_color
