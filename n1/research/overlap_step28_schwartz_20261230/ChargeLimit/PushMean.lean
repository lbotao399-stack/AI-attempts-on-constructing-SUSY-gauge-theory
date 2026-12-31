import ChargeLimit.PushLaw
import ChargeLimit.PushIntegral

/-! One common, pointwise conditional mean for all bounded measurable marks. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {D E : Type*} [AddCommGroup D] [Module ℂ D] [Module.Finite ℂ D]
  [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
variable {F G : GaugeField (N*2) → D}

def mean (F : GaugeField (N*2) → D) (V : GaugeField N) : D :=
  sumHaar (fun H => F (fill false H V))

omit [Module.Finite ℂ D] in
lemma on_section (hf : Tame F) (r : Bool) (V : GaugeField N) :
    Tame (fun H => F (fill r H V)) :=
  compose hf (section_cont r V).measurable

theorem mean_coeff (hf : Tame F) (r : Bool) (V : GaugeField N) (φ : D →ₗ[ℂ] ℂ) :
    φ (mean F V) = ∫ H, φ (F (fill r H V)) ∂gaugeMeasure (N*2) := by
  rw [mean,coeff (on_section hf false V)]
  cases r
  · rfl
  have e (s : Bool) : (∫ H, φ (F (fill s H V)) ∂gaugeMeasure (N*2)) =
      ∫ U, φ (F U) ∂onFiber s V :=
    (integral_map (section_cont s V).measurable.aemeasurable
      (hf φ).1.aestronglyMeasurable).symm
  rw [e false,e true,one_law]

lemma mean_add (hf : Tame F) (hg : Tame G) (V : GaugeField N) :
    mean (fun U => F U + G U) V = mean F V + mean G V :=
  add (on_section hf false V) (on_section hg false V)

lemma mean_map (hf : Tame F) (V : GaugeField N) (L : D →ₗ[ℂ] E) :
    mean (fun U => L (F U)) V = L (mean F V) := map (on_section hf false V) L

lemma pull (hf : Tame F) {G : GaugeField (N*2) → E} (hg : Tame G)
    (V : GaugeField N) (L : D →ₗ[ℂ] E)
    (h : ∀ U, fermionLinks U = V → G U = L (F U)) :
    mean G V = L (mean F V) := by
  apply test_ext
  intro φ
  rw [mean_coeff hg false,← mean_map hf V L,mean_coeff (hf.map L) false]
  exact integral_congr_ae (Eventually.of_forall fun H => congrArg φ (h _ (links false H V)))

end ChargeLimit.Push
