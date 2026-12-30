import SeaFrames.Chiral

/-! A single measurable half of the path sign recovers exactly half the original complex word, including its phase. -/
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
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)

include hs in
theorem signed_read (hne : x ≠ y) (f w : Family s) :
    value s f (pairedFamily s (reroot p a b w)) (signTag p a b) = physical s f w := by
  have h := switch_value hs p a b hne f w (fun _ => 1)
  simpa only [mul_one, value_const hs, one_mul, physical, pairedFamily] using h

theorem event (P : Field s × ℝ) :
    positiveHalf (signTag p a b) P = 0 ∨ positiveHalf (signTag p a b) P = 1 :=
  sign_is_event (q:=signTag p a b) (fun Q => (tag_range p a b Q).symm) P

include hs in
theorem half_read (hne : x ≠ y) (hf : Controlled s f A) (hw : Controlled s w B)
    (fi : Rooted (x,a) f) (wi : Rooted (x,a) w) :
    (2:ℂ) * value s f (pairedFamily s (reroot p a b w)) (positiveHalf (signTag p a b)) =
      physical s f w := by
  have hc := paired_control (controlled_root p a b hw)
  have hq := tag_meas (s:=s) p a b
  have hb := fun P => (tag_norm (s:=s) p a b P).le
  have h0 := ordered_zero hs (pair_ne hne) fi (new_root p a b wi)
  rw [represent hs hf hc (half_meas hq) (event_unit (event p a b)),
    double_integral le_rfl (direction_int hs hf hc) hq hb, ← represent hs hf hc hq hb,
    signed_read hs p a b hne, SeaRecords.total hs hf hc]
  change physical s f w + physical s f (reroot p a b w) = _
  rw [h0,add_zero]

#print axioms XuGap.SeaFrames.signed_read
#print axioms XuGap.SeaFrames.event
#print axioms XuGap.SeaFrames.half_read

end XuGap.SeaFrames
