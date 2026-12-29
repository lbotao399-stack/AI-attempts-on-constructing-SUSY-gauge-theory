import RegularFinite

/-!
# Disjoint half-open unit cells and translation of volume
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

def tileIndex (x : Vec) : Shift := fun i => ⌊x i⌋
def tilePoint (x : Vec) : Vec := fun i => Int.fract (x i)
def coverTile (k : Shift) : Set Vec := {x | tileIndex x = k}

theorem tile_shift (k : Shift) (x : Vec) :
    tileIndex (shiftVec k x) = tileIndex x+k ∧ tilePoint (shiftVec k x) = tilePoint x := by
  constructor <;> funext i <;> simp [tileIndex,tilePoint,shiftVec]

theorem tile_recover (x : Vec) : shiftVec (tileIndex x) (tilePoint x) = x := by
  funext i
  exact sub_add_cancel (x i) (⌊x i⌋:ℝ)

theorem point_unit (x : Vec) : tilePoint x ∈ unitCell :=
  Set.mem_univ_pi.mpr fun i => ⟨Int.fract_nonneg (x i),Int.fract_lt_one (x i)⟩

theorem tile_index_zero {x : Vec} : tileIndex x = 0 ↔ x ∈ unitCell :=
  ⟨fun h => Set.mem_univ_pi.mpr fun i => Int.floor_eq_zero_iff.mp (congrFun h i),
    fun h => funext fun i => Int.floor_eq_zero_iff.mpr (Set.mem_univ_pi.mp h i)⟩

theorem tile_base {x : Vec} (h : x ∈ unitCell) : tilePoint x = x := by
  have q := tile_recover x
  rwa [tile_index_zero.mpr h,translate_zero] at q

theorem tile_preimage (k : Shift) : shiftVec k ⁻¹' coverTile k = unitCell := by
  ext x
  change tileIndex (shiftVec k x) = k ↔ x ∈ unitCell
  rw [(tile_shift k x).1,add_eq_right,tile_index_zero]

theorem translate_measure (k : Shift) :
    MeasurePreserving (shiftVec k) ∧ MeasurableEmbedding (shiftVec k) :=
  ⟨measurePreserving_add_right volume (fun i => (k i:ℝ)),
   (MeasurableEquiv.addRight (fun i => (k i:ℝ))).measurableEmbedding⟩

theorem tile_measurable (k : Shift) : MeasurableSet (coverTile k) := by
  have t : Measurable tileIndex := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i).floor
  exact t (measurableSet_singleton k)

theorem tile_disjoint : Pairwise (Function.onFun Disjoint coverTile) := by
  intro i j a
  exact Set.disjoint_left.mpr fun _ u v => a (Eq.trans (Eq.symm u) v)

theorem tiles_all : ⋃ k, coverTile k = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨tileIndex x,rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.tile_shift
#print axioms XuGap.MagneticGrid.tile_recover
#print axioms XuGap.MagneticGrid.point_unit
#print axioms XuGap.MagneticGrid.tile_index_zero
#print axioms XuGap.MagneticGrid.tile_base
#print axioms XuGap.MagneticGrid.tile_preimage
#print axioms XuGap.MagneticGrid.translate_measure
#print axioms XuGap.MagneticGrid.tile_measurable
#print axioms XuGap.MagneticGrid.tile_disjoint
#print axioms XuGap.MagneticGrid.tiles_all
