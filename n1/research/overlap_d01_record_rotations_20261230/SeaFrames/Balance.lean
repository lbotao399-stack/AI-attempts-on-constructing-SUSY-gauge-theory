import SeaFrames.Exact

/-! For a separating twist the missing bit costs the entire best reading of the original pair. This holds for any invariant Borel record. -/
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
variable {Y : Type*} [mY : MeasurableSpace Y] {R : Field s × ℝ → Y}
variable {t : Label s.reference.geometry.n}

theorem norms_of_outcomes (f w : Family s) (R : Field s × ℝ → Y) :
    magnitudes s f w (MeasurableSpace.comap R mY) =
      (fun z : ℂ => ‖z‖) '' outcomes s f w R := by
  ext r
  constructor
  · rintro ⟨q,hq,hb,rfl⟩
    exact ⟨_,⟨q,hq,hb,rfl⟩,rfl⟩
  · rintro ⟨_,⟨q,hq,hb,rfl⟩,rfl⟩
    exact ⟨q,hq,hb,rfl⟩

include hs in
theorem preserved (hne : x ≠ y) (hf : Controlled s f A) (hw : Controlled s w B)
    (fi : Rooted (x,a) f) (wi : Rooted (x,a) w)
    (hi : tone t (x,a) = -1) (hj : tone t (y,b) = 1)
    (hr : Measurable R) (hr' : ∀ P, R (shiftPoint (twist t) P) = R P) :
    best s f (pairedFamily s (reroot p a b w))
        (MeasurableSpace.comap (withSign p a b R) inferInstance) =
      best s f (pairedFamily s w) (MeasurableSpace.comap R mY) := by
  have h := restricted_optimum hs hf (paired_control (controlled_root p a b hw))
    (tag_record p a b hr).comap_le
  rw [norms_of_outcomes, exact_set hs p a b hne hf hw fi wi hi hj hr hr', ← norms_of_outcomes] at h
  exact h.unique (restricted_optimum hs hf (paired_control hw) hr.comap_le)

include hs in
theorem lost (hf : Controlled s f A) (hw : Controlled s w B)
    (fi : Rooted (x,a) f) (wi : Rooted (x,a) w)
    (hi : tone t (x,a) = -1) (hj : tone t (y,b) = 1)
    (hr : Measurable R) (hr' : ∀ P, R (shiftPoint (twist t) P) = R P) :
    best s f (pairedFamily s (reroot p a b w)) (MeasurableSpace.comap R mY) = 0 :=
  record_zero hs hf (controlled_root p a b hw) fi (new_root p a b wi) hi hj hr hr'

#print axioms XuGap.SeaFrames.norms_of_outcomes
#print axioms XuGap.SeaFrames.preserved
#print axioms XuGap.SeaFrames.lost

end XuGap.SeaFrames
