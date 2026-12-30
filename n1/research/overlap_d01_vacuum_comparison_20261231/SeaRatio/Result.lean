import SeaRatio.Budget

/-! Comparison of the actual prescribed pair and recorded sign decision at any mass below a physical partition bound. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaEndpoint
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
  {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
include ht hu

variable {b₀ e : ℝ}

theorem marked_window (upper : t ≤ b₀) (hb : b₀ ≤ 1) (p : Budget r b₀ e) :
    (∀ φ : Test, Measurable φ → (∀ z, ‖φ z‖ ≤ 1) →
      ‖raw (tuned r t ht hu) x i l a b (φ ∘ jointReport (s:=bare r) (.edge x i)) -
        raw (bare r) x i l a b (φ ∘ jointReport (s:=bare r) (.edge x i))‖ ≤
          e / (1+e) * ceiling) ∧
    (∀ E : Set (SU2 × ℝ), |(productLaw (tuned r t ht hu) a b).real E -
      (edgeLaw r a b).real E| ≤ e / (1+e) * (ceiling / 2)) ∧
    ∀ m : MeasurableSpace (SU2 × ℝ), m ≤ Prod.instMeasurableSpace →
      |recovered (tuned r t ht hu) x i l a b m - available r a b m| ≤ e / (1+e) * ceiling ∧
      ∀ q : Test, excess (tuned r t ht hu) x i l a b m q = 0 →
        lost r a b q ≤ optimum r a b m + e * (ceiling / 2) := by
  have u := budget_fraction r hb p le_rfl ht.le upper
  have d := mul_le_mul_of_nonneg_right u ceiling_pos.le
  have c := half_pos ceiling_pos
  refine ⟨fun _ hφ bφ => (original_pair r x i l a b ht hu hφ bφ).trans d, ?_,
    fun _ hm => ⟨(best_difference r x i l a b ht hu hm).trans d,?_⟩⟩
  · intro E
    rw [← coloured_pos r a b ht hu,← coloured_zero]
    exact (joint_event r a b le_rfl ht.le hu E).trans (mul_le_mul_of_nonneg_right u c.le)
  · intro q hq
    exact (trained_transfer r x i l a b ht hu hm q hq).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (charge r hb p le_rfl ht.le upper) c.le) _)

#print axioms XuGap.SeaRatio.marked_window

end XuGap.SeaRatio
