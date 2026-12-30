import GoT.Proof.BorelCalculus

/-!
# Reflection of the polarized finite measures
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open BorelCalculus
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (μ : H → Measure E4)

def reflected (v : H) : Measure E4 := (μ v).map fun p => -p

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
theorem finite_reflected (k : ∀ v, IsFiniteMeasure (μ v)) (v : H) :
    IsFiniteMeasure (reflected μ v) := by
  letI := k v
  unfold reflected
  infer_instance

theorem integrate_map {f : E4 → ℂ} (hf : BddSymbol f) (a b : H) :
    B (reflected μ) f a b = B μ (fun p => f (-p)) a b := by
  have e (v : H) : ∫ p, f p ∂reflected μ v = ∫ p, f (-p) ∂μ v :=
    integral_map (measurable_neg.aemeasurable) hf.1.aestronglyMeasurable
  simp only [B,e]

theorem evaluate_character (x : E4) (a b : H) :
    B (reflected μ) (character x) a b = B μ (character (-x)) a b := by
  rw [integrate_map μ (character_bdd x)]
  have e : (fun p => character x (-p)) = character (-x) := by
    funext p
    simp only [character,PiLp.neg_apply,mul_neg,neg_mul]
  rw [e]

theorem ext_cone (z : ∀ v, μ v forwardConeᶜ = 0) {f g : E4 → ℂ}
    (e : ∀ p ∈ forwardCone, f p = g p) (a b : H) : B μ f a b = B μ g a b := by
  have j (v : H) : ∫ p, f p ∂μ v = ∫ p, g p ∂μ v := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ p ∂μ v, p ∈ forwardCone from z v] with p hp
    exact e p hp
  simp only [B,j]

#print axioms LocalCommutant.reflected
#print axioms LocalCommutant.finite_reflected
#print axioms LocalCommutant.integrate_map
#print axioms LocalCommutant.evaluate_character
#print axioms LocalCommutant.ext_cone
end LocalCommutant
