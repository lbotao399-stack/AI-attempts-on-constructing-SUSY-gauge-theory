import ChargeLimit.TreeHaarFiber
import ChargeLimit.PushTotal

/-! Integral formulas for all marks and the smaller formula for marks fixed by anchored gauge reduction. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

variable {F : Links (Free N)}

variable {G : Links (Child N)}

def Invariant {D : Type*} (f : GaugeField (N*2) → D) : Prop :=
  ∀ U, f (reduce U) = f U

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : GaugeField (N*2) → E}

lemma fiber_integral (hm : StronglyMeasurable f) (r : Bool) (V : GaugeField N) :
    (∫ U, f U ∂Push.onFiber r V) = ∫ p, f (rebuild V p) ∂pairLaw N := by
  rw [← (on_fiber r V).map_eq,integral_map (rebuild_cont V).measurable.aemeasurable
    hm.aestronglyMeasurable]

lemma smaller (hm : StronglyMeasurable f) (hi : Invariant f) (r : Bool) (V : GaugeField N) :
    (∫ U, f U ∂Push.onFiber r V) = ∫ F, f (fill V F) ∂law (Free N) := by
  rw [← integral_map (section_cont V).measurable.aemeasurable hm.aestronglyMeasurable,
    ← reduced_law r V,integral_map (reduce_cont N).measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [hi _]

variable {D : Type*} [AddCommGroup D] [Module ℂ D] [Module.Finite ℂ D]
variable {O : GaugeField (N*2) → D}

theorem on_mean (h : Tame O) (V : GaugeField N) (φ : D →ₗ[ℂ] ℂ) :
    φ (Push.mean O V) = ∫ U, φ (O U) ∂Push.onFiber true V := by
  rw [Push.mean_coeff h true,Push.onFiber,integral_map (Push.section_cont true V).measurable.aemeasurable
    (h φ).1.aestronglyMeasurable]

theorem full_mean (h : Tame O) (V : GaugeField N) (φ : D →ₗ[ℂ] ℂ) :
    φ (Push.mean O V) = ∫ p, φ (O (rebuild V p)) ∂pairLaw N :=
  (on_mean h V φ).trans (fiber_integral (h φ).1.stronglyMeasurable true V)

theorem fixed_mean (h : Tame O) (hi : Invariant O) (V : GaugeField N) (φ : D →ₗ[ℂ] ℂ) :
    φ (Push.mean O V) = ∫ F, φ (O (fill V F)) ∂law (Free N) :=
  (on_mean h V φ).trans (smaller (h φ).1.stronglyMeasurable
    (fun U => congrArg φ (hi U)) true V)

theorem total (h : Tame O) (hi : Invariant O) (φ : D →ₗ[ℂ] ℂ) :
    (∫ U, φ (O U) ∂gaugeMeasure (N*2)) =
      ∫ V, ∫ F, φ (O (fill V F)) ∂law (Free N) ∂gaugeMeasure N := by
  rw [← Push.total_coeff h φ]
  simp only [fixed_mean h hi]

end ChargeLimit.TreeHaar
