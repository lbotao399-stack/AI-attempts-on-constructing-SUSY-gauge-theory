import Paper.Index
import Paper.Haar
import YM.Wilson.Law

/-! # The link conversion preserves Haar probability -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open MeasureTheory Filter
theorem continuous_toE : Continuous (toE : SU2 → E) :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem continuous_ofE : Continuous (ofE : E → SU2) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem push_haar : MeasurePreserving (toE : SU2 → E) haar group.probHaar := by
  have a := continuous_toE.measurable
  haveI : (Measure.map (toE : SU2 → E) haar).IsHaarMeasure :=
    Measure.isHaarMeasure_map haar toE continuous_toE (fun x => ⟨ofE x,rfl⟩)
      (by rw [cocompact_eq_bot]; exact tendsto_bot)
  haveI := Measure.isProbabilityMeasure_map (μ:=haar) a.aemeasurable
  exact ⟨a,Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- The same gauge field in the two presentations of SU(2). -/
def fieldEquiv (N : ℕ+) : GaugeField N ≃ᵐ Bkg N where
  toFun U z := toE (U z)
  invFun V z := ofE (V z)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (continuous_pi fun i => continuous_toE.comp (continuous_apply i)).measurable
  measurable_invFun := (continuous_pi fun i => continuous_ofE.comp (continuous_apply i)).measurable

/-- The conversion preserves the probability measure, without a volume factor. -/
theorem push_prior (N : ℕ+) : MeasurePreserving (fieldEquiv N) (gaugeMeasure N)
    (YM.Wilson.prior group N) :=
  measurePreserving_pi (f:=fun _ => (toE : SU2 → E)) _ _ (fun _ => push_haar)

theorem integral_prior (N : ℕ+) (f : Bkg N → ℂ) :
    (∫ U, f (fun z => toE (U z)) ∂gaugeMeasure N) =
      ∫ V, f V ∂YM.Wilson.prior group N :=
  (push_prior N).integral_comp' f

theorem integrable_prior (N : ℕ+) (f : Bkg N → ℂ) :
    Integrable f (YM.Wilson.prior group N) ↔
      Integrable (fun U => f (fun z => toE (U z))) (gaugeMeasure N) := by
  rw [← (push_prior N).map_eq]
  exact (fieldEquiv N).measurableEmbedding.integrable_map_iff

end
end Paper.Occupied
