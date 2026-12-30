import RegularLift

/-!
# Every L² column in the original cube lifts to a locally integrable field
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

theorem tile_integrable (a : Integrable u unitMeasure) (k : Shift) :
    IntegrableOn (seamExtension u) (coverTile k) := by
  obtain ⟨m,h⟩ := translate_measure k
  rw [←m.integrableOn_comp_preimage h,tile_preimage]
  have i : AEStronglyMeasurable (fun x : Vec => x) unitMeasure := continuous_id.aestronglyMeasurable
  have r : AEStronglyMeasurable (fun x => (x,u x)) unitMeasure := i.prodMk a.1
  have e := (change_color k).comp_aestronglyMeasurable r
  have q : Integrable (fun x => fiberAct (twistRead k x) (u x)) unitMeasure :=
    a.mono e (Eventually.of_forall fun x => le_of_eq ((fiberAct (twistRead k x)).norm_map _))
  apply q.congr
  filter_upwards [translated_base k u] with x h
  exact h.symm

theorem compact_tiles (h : IsCompact K) :
    ∃ s : Finset Shift, K ⊆ ⋃ k ∈ s, coverTile k := by
  obtain ⟨s,t⟩ := finite_translates (isCompact_Icc (a:=(0:Vec)) (b:=1)) h
  refine ⟨s,fun x u => Set.mem_iUnion.mpr ⟨tileIndex x,Set.mem_iUnion.mpr ⟨?_,rfl⟩⟩⟩
  by_contra e
  exact t _ (in_cube (point_unit x)) (tileIndex x) e (by rwa [tile_recover])

theorem lift_locally_integrable (a : Integrable u unitMeasure) :
    LocallyIntegrable (seamExtension u) := by
  apply locallyIntegrable_iff.mpr
  intro K h
  obtain ⟨s,t⟩ := compact_tiles h
  exact (integrableOn_finset_iUnion.mpr (fun i _ => tile_integrable a i)).mono_set t

theorem cell_locally_integrable (X : CellSpace) : LocallyIntegrable (seamExtension X) :=
  lift_locally_integrable ((Lp.memLp X).integrable (by norm_num))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.tile_integrable
#print axioms XuGap.MagneticGrid.compact_tiles
#print axioms XuGap.MagneticGrid.lift_locally_integrable
#print axioms XuGap.MagneticGrid.cell_locally_integrable
