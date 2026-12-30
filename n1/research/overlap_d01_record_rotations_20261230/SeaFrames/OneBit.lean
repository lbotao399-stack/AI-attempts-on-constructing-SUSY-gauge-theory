import SeaFrames.Fold
import SeaFrames.Reveal

/-! The unoriented phase is completely invisible across distinct roots. Adding its orientation as a single two-valued coordinate recovers the entire variation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {i j t : Label s.reference.geometry.n}

def unoriented (s : ActualU1ResidualStage) (f w : Family s) : Spectator s :=
  folded ∘ maximizing s f w

def tagged (s : ActualU1ResidualStage) (f w : Family s) (p : Field s × ℝ) : ℂ × ℂ :=
  (unoriented s f w p, bit (maximizing s f w p))

include hs in
theorem unoriented_meas (hf : Measurable f) (hw : Measurable w) :
    Measurable (unoriented s f w) :=
  folded_meas.comp (maximum_meas hs hf hw)

include hs in
theorem tagged_meas (hf : Measurable f) (hw : Measurable w) :
    Measurable (tagged s f w) :=
  (unoriented_meas hs hf hw).prodMk (bit_meas.comp (maximum_meas hs hf hw))

include hs in
theorem unseen (hf : Controlled s f A) (hw : Controlled s w B)
    (hne : i ≠ j) (fi : Rooted i f) (wj : Rooted j w) :
    best s f (pairedFamily s w)
      (MeasurableSpace.comap (unoriented s f (pairedFamily s w)) inferInstance) = 0 := by
  obtain ⟨t,hi,hj⟩ := separate hne
  apply record_zero hs hf hw fi wj hi hj (unoriented_meas hs hf.meas (paired_control hw).meas)
  intro p
  change folded (phase (atom s f w (shiftPoint (twist t) p))) = folded (phase (atom s f w p))
  rw [signed_atom hs fi wj hi hj, folded_phase]

include hs in
theorem seen (hf : Controlled s f A) (hw : Controlled s w B) :
    best s f w (MeasurableSpace.comap (tagged s f w) inferInstance) = readTV s f w := by
  have hm := (tagged_meas hs hf.meas hw.meas).comap_le
  refine le_antisymm (best_le hs hf hw hm) ((restricted_optimum hs hf hw hm).2 ?_)
  refine ⟨maximizing s f w, ?_,fun p => (maximum_norm s f w p).le, ?_⟩
  · have hr : Measurable[MeasurableSpace.comap (tagged s f w) inferInstance] (tagged s f w) :=
      Measurable.of_comap_le le_rfl
    convert hr.snd.mul hr.fst using 1
    exact funext fun p => (unfold_bit (maximizing s f w p)).symm
  · rw [maximum_value hs, Complex.norm_real, Real.norm_of_nonneg (tv_pos hs f w)]

#print axioms XuGap.SeaFrames.unoriented
#print axioms XuGap.SeaFrames.tagged
#print axioms XuGap.SeaFrames.unoriented_meas
#print axioms XuGap.SeaFrames.tagged_meas
#print axioms XuGap.SeaFrames.unseen
#print axioms XuGap.SeaFrames.seen

end XuGap.SeaFrames
