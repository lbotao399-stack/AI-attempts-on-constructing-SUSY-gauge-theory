import XuGap.TraceLevels
import XuGap.FaceMarginal
import XuGap.PlaquetteFlags

/-!
# Simultaneous removal of barriers for actual finite flags

Thresholds can vary with the entire prefix. Countability handles
unused prefixes and lengths as well. These are link-Haar null sets,
so the statement applies to the undivided sources, too.
-/

noncomputable section
open MeasureTheory Matrix
open scoped Quaternion Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable (r : ActualU1FiniteRegulator)

theorem original_face_avoid (x : Site r.geometry.n) {i j : Fin 4} (hij : i < j) (t : ℝ) :
    ∀ᵐ U ∂linkMeasure r.geometry.n, faceChord U x i j ≠ t := by
  have h := (squarePath_haar r.geometry.lower (tupleSite r.geometry.n x)
    (ne_of_lt hij)).quasiMeasurePreserving.ae (gaugeChord_avoid t)
  rw [← (tupleConfig_haar r.geometry.n).map_eq]
  apply (ae_map_iff (tupleConfig_haar r.geometry.n).measurable.aemeasurable
    (isOpen_ne_fun (faceChord_continuous x i j) continuous_const).measurableSet).mpr
  filter_upwards [h] with U hu
  rw [faceChord,tupleConfig_plaquette,norm_sub_rev,← spinDoublet_one,← spinDoublet_sub,
    spinDoublet_norm]
  exact hu

def offBarriers (t : (k : ℕ) → (Fin k → Bool) → ℝ) (U : r.gaugeConfig) : Prop :=
  ∀ (k : ℕ) (b : Fin k → Bool) (x : Site r.geometry.n) (i j : Fin 4),
    i < j → faceChord U x i j ≠ t k b

theorem original_off_barriers (t : (k : ℕ) → (Fin k → Bool) → ℝ) :
    ∀ᵐ U ∂linkMeasure r.geometry.n, offBarriers r t U := by
  unfold offBarriers
  simp only [ae_all_iff]
  intro k b x i j h
  exact original_face_avoid r x h (t k b)

theorem actualU1Law_off_barriers (t : (k : ℕ) → (Fin k → Bool) → ℝ) :
    ∀ᵐ U ∂actualU1Law r, offBarriers r t U :=
  (withDensity_absolutelyContinuous _ _).ae_le (original_off_barriers r t)

theorem original_rough_strict (t : (k : ℕ) → (Fin k → Bool) → ℝ) (U : r.gaugeConfig)
    (hU : offBarriers r t U) (k : ℕ) (b : Fin k → Bool) (A : Set (Site r.geometry.n)) :
    U ∉ roughAt A (t k b) ↔ ∀ x i j, i < j → faceTouches A x i j → faceChord U x i j < t k b := by
  constructor
  · intro h x i j hij ha
    exact lt_of_le_of_ne (le_of_not_gt fun ht => h ⟨x,i,j,hij,ha,ht⟩) (hU k b x i j hij)
  rintro h ⟨x,i,j,hij,ha,ht⟩
  exact (not_lt.mpr (h x i j hij ha).le) ht

end XuGap

#print axioms XuGap.original_face_avoid
#print axioms XuGap.original_off_barriers
#print axioms XuGap.actualU1Law_off_barriers
#print axioms XuGap.original_rough_strict
