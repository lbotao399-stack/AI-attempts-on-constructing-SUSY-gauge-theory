import TwistedVacuum.Compact
import TwistedVacuum.Boundary

/-! Ordinary, signed and magnetic channels with the same half-amplitude. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {Z : Type} {K : Z → Z → ℝ} {τ : Z → Z} {ε : ℝ}


def cut (K : Z → Z → ℝ) (x : X → Z) (f : X → ℝ) (a b : X) : ℝ :=
  f a * f b * K (x a) (x b)

def exit (K : Z → Z → ℝ) (τ : Z → Z) (x : X → Z) (f : X → ℝ) (a b : X) : ℝ :=
  f a * f b * K (x a) (τ (x b))

theorem Reflection.positive_integral (h : Reflection K τ) (he : ε * ε = 1)
    (x : X → Z) (f : X → ℝ) (hc : Continuous (Function.uncurry (cut K x f)))
    (ht : Continuous (Function.uncurry (exit K τ x f))) :
    0 ≤ total μ (fun a b => cut K x f a b + ε * exit K τ x f a b) := by
  have eq : (fun a b => cut K x f a b + ε * exit K τ x f a b) =
      cut (channel K τ ε) x f := by
    funext a b
    unfold cut exit channel
    ring
  rw [eq]
  apply compact_nonneg
  · intro a b
    unfold cut
    rw [mul_comm (f a), h.symm_channel]
  · rw [← eq]
    exact hc.add (continuous_const.mul ht)
  · intro r v
    exact rankOne (fun i => f (v i)) _ (h.positive_channel he (x ∘ v))

theorem total_add_scale {F G : X → X → ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G)) (c : ℝ) :
    total μ (fun a b => F a b + c * G a b) = total μ F + c * total μ G := by
  have h (a : X) : row μ (fun a b => F a b + c * G a b) a = row μ F a + c * row μ G a := by
    have f : Integrable (F a) μ := (hf.comp (continuous_const.prodMk continuous_id)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have g : Integrable (G a) μ := (hg.comp (continuous_const.prodMk continuous_id)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold row
    rw [integral_add f (g.const_mul _), integral_const_mul]
  have f : Integrable (row μ F) μ := (compact_integral hf).integral_prod_left
  have g : Integrable (row μ G) μ := (compact_integral hg).integral_prod_left
  unfold total
  simp_rw [h]
  rw [integral_add f (g.const_mul _), integral_const_mul]

theorem Reflection.bound (h : Reflection K τ) (x : X → Z) (f : X → ℝ)
    (hc : Continuous (Function.uncurry (cut K x f)))
    (ht : Continuous (Function.uncurry (exit K τ x f))) :
    |total μ (exit K τ x f)| ≤ total μ (cut K x f) := by
  have p := h.positive_integral (μ := μ) (ε := 1) (by norm_num) x f hc ht
  have m := h.positive_integral (μ := μ) (ε := -1) (by norm_num) x f hc ht
  rw [total_add_scale hc ht] at p m
  rw [abs_le]
  constructor <;> linarith

#print axioms TwistedVacuum.cut
#print axioms TwistedVacuum.exit
#print axioms TwistedVacuum.Reflection.positive_integral
#print axioms TwistedVacuum.total_add_scale
#print axioms TwistedVacuum.Reflection.bound

end TwistedVacuum
end
