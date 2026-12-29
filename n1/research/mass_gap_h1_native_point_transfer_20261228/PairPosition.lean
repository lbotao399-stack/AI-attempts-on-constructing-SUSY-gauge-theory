import D4Bridge.MovingPairs

/-! Two labeled fields move independently at fixed energy. The separation and the cost are only bounded locally. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable {x y : Spatial} {i j : ι}

def labelPair (Z : ContinuumSector J Λ ι) (x y : Spatial) (i j : ι) :=
  J.atPair physicalUnit x y (Z.pointSlice i physicalUnit) (Z.pointSlice j physicalUnit)

theorem label_continuous (Z : ContinuumSector J Λ ι) (i j : ι) (c : ℝ)
    {z : Spatial × Spatial} (h : z.1 ≠ z.2) :
    ContinuousAt (fun z : Spatial × Spatial => labelPair Z z.1 z.2 i j c) z := by
  have hb := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  let r := ‖z.2-z.1‖/16
  have hr : 0 < r := by unfold r; positivity
  let w : ContDiffBump (0:ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  let S := {p : Spatial × Spatial | 6*(r+w.rOut) < ‖p.2-p.1‖}
  have hz : z ∈ S := by change 6*(r+r) < _; unfold r; linarith
  have ho : IsOpen S := isOpen_lt continuous_const (continuous_snd.sub continuous_fst).norm
  refine ContinuousWithinAt.continuousAt ?_ (ho.mem_nhds hz)
  rw [continuousWithinAt_iff_continuousAt_restrict _ hz]
  have hl := (continuous_fst.comp (continuous_subtype_val (p := fun p => p ∈ S))).tendsto ⟨z,hz⟩
  have hh := (continuous_snd.comp (continuous_subtype_val (p := fun p => p ∈ S))).tendsto ⟨z,hz⟩
  exact variable_pair (Z.pointApprox i physicalUnit hr) (Z.pointApprox j physicalUnit hr)
    (Z.point_entry physicalUnit i).coherent (Z.point_entry physicalUnit j).coherent hl hh
    (w := w) (fun p => p.property) c

#print axioms XuGap.NativeSchwartz.labelPair
#print axioms XuGap.NativeSchwartz.label_continuous
end XuGap.NativeSchwartz
