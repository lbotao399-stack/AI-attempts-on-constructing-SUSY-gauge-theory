import SeaFrames.Sign

/-! Any record unchanged by a single separating rotation gives zero optimum for two distinct roots. This includes the complete height without discretization. -/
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
variable {Y : Type*} [mY : MeasurableSpace Y] {R : Field s × ℝ → Y}

theorem constant_on_fibers {q : Spectator s} (hq : Measurable[MeasurableSpace.comap R mY] q)
    {p p' : Field s × ℝ} (e : R p = R p') : q p = q p' :=
  fiber_eq (r := R) (hq.mono (MeasurableSpace.comap_mono le_top) le_rfl) e

include hs in
theorem record_zero (hf : Controlled s f A) (hw : Controlled s w B)
    (fi : Rooted i f) (wj : Rooted j w)
    (hi : tone t i = -1) (hj : tone t j = 1) (hr : Measurable R)
    (hr' : ∀ p, R (shiftPoint (twist t) p) = R p) :
    best s f (pairedFamily s w) (MeasurableSpace.comap R mY) = 0 := by
  obtain ⟨q,hq,_,e⟩ := (restricted_optimum hs hf (paired_control hw) hr.comap_le).1
  have h : q ∘ shiftPoint (twist t) = q := funext fun p => constant_on_fibers hq (hr' p)
  rw [← e, fixed_zero hs fi wj hi hj h, norm_zero]

include hs in
theorem height_zero (hf : Controlled s f A) (hw : Controlled s w B)
    (hne : i ≠ j) (fi : Rooted i f) (wj : Rooted j w) :
    best s f (pairedFamily s w) (MeasurableSpace.comap Prod.snd inferInstance) = 0 := by
  obtain ⟨t,hi,hj⟩ := separate hne
  exact record_zero hs hf hw fi wj hi hj measurable_snd (fun _ => rfl)

#print axioms XuGap.SeaFrames.constant_on_fibers
#print axioms XuGap.SeaFrames.record_zero
#print axioms XuGap.SeaFrames.height_zero

end XuGap.SeaFrames
