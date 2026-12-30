import SeaFrames.Linearity
import SeaFrames.Split

/-! The accessible complex values of the original word embed into those of the changed word by one oriented open-path test. -/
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

def outcomes (s : ActualU1ResidualStage) (f w : Family s) (R : Field s × ℝ → Y) : Set ℂ :=
  {z | ∃ q : Spectator s, Measurable[MeasurableSpace.comap R mY] q ∧
    (∀ P, ‖q P‖ ≤ 1) ∧ value s f w q = z}

def withSign (R : Field s × ℝ → Y) : Field s × ℝ → Y × ℂ := augmented R (signTag p a b)

theorem tag_record (hr : Measurable R) : Measurable (withSign p a b R) :=
  hr.prodMk (tag_meas p a b)

include hs in
theorem attainable (hne : x ≠ y) (f w : Family s) (R : Field s × ℝ → Y) :
    outcomes s f (pairedFamily s w) R ⊆
      outcomes s f (pairedFamily s (reroot p a b w)) (withSign p a b R) := by
  rintro z ⟨q,hq,hb,eq⟩
  refine ⟨fun P => signTag p a b P * q P, ?_, ?_, (switch_value hs p a b hne f w q).trans eq⟩
  · have h : Measurable[MeasurableSpace.comap (withSign p a b R) inferInstance]
        (withSign p a b R) := Measurable.of_comap_le le_rfl
    exact h.snd.mul (hq.mono h.fst.comap_le le_rfl)
  · intro P
    dsimp only
    rw [norm_mul, tag_norm, one_mul]
    exact hb P

#print axioms XuGap.SeaFrames.outcomes
#print axioms XuGap.SeaFrames.withSign
#print axioms XuGap.SeaFrames.tag_record
#print axioms XuGap.SeaFrames.attainable

end XuGap.SeaFrames
