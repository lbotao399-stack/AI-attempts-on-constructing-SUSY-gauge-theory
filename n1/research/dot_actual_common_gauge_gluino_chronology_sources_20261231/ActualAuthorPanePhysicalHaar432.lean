import ActualAuthorPanePhysicalReads432
import Paper.Haar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi

/-! The actual author and Paper probability Haar laws agree under the matrix-coordinate
equivalence; no determinant or cutoff replacement is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Paper

open YM YM.CF YM.CF.SU YM.CF.Skye YM.CF.Cube YM.Lattice
open MeasureTheory Set

lemma actualOfEContinuous432 : Continuous (ofE : E → SU2) :=
  SU.group.continuous_mat.subtype_mk _

lemma actualOfEHaar432 :
    MeasurePreserving (ofE : E → SU2) SU.group.probHaar haar :=
  MonoidHom.measurePreserving (f:=ofE) actualOfEContinuous432
    (fun g => ⟨toE g,of_to g⟩) (by simp)

lemma actualPanePhysicalHaar432 (n : Side) :
    MeasurePreserving (actualPaneToPhysical432 n)
      (YM.Wilson.prior SU.group (More n)) (gaugeMeasure (n*2)) := by
  have he := actualOfEHaar432
  refine ⟨(continuous_pi fun e => actualOfEContinuous432.comp (continuous_apply e)).measurable,?_⟩
  unfold YM.Wilson.prior gaugeMeasure actualPaneToPhysical432
  letI : ∀ e : Lattice (n*2) × Fin 4,
      SigmaFinite (Measure.map (ofE : E → SU2) SU.group.probHaar) :=
    fun _ => by rw [he.map_eq]; infer_instance
  rw [Measure.pi_map_pi (fun _ => he.measurable.aemeasurable)]
  simp_rw [he.map_eq]

end Paper
