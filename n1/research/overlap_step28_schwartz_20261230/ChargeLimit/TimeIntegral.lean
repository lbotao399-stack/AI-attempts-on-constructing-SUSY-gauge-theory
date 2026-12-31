import ChargeLimit.TimeSmooth

/-! Integrating a stencil requires only integrability of
individual slices. Differentiation under the integral is avoided. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : ℝ → X → ℝ}

lemma diff_factor (c : ℝ) (n : ℕ) (h : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Δ n h (fun r => c * f r) t = c * Δ n h f t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [diff_succ,ih,ih,diff_succ,mul_sub]

lemma diff_integral (hh : 0 ≤ h)
    (hi : ∀ r ∈ Icc t (t+n*h), Integrable (u r) μ) :
    Integrable (fun z => Δ n h (fun r => u r z) t) μ ∧
    Δ n h (fun r => ∫ z, u r z ∂μ) t = ∫ z, Δ n h (fun r => u r z) t ∂μ := by
  induction n generalizing t with
  | zero => exact ⟨hi t (by simp),rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hi
    obtain ⟨hi₁,he₁⟩ := ih (t:=t) (fun r hr => hi r ⟨hr.1,by linarith [hr.2]⟩)
    obtain ⟨hi₂,he₂⟩ := ih (t:=t+h) (fun r hr =>
      hi r ⟨by linarith [hr.1],by linarith [hr.2]⟩)
    refine ⟨hi₁.sub' hi₂,?_⟩
    rw [diff_succ,he₁,he₂,← integral_sub hi₁ hi₂]
    rfl

theorem integrated_bound {w : X → ℝ} (hw : Integrable w μ)
    (hh : 0 ≤ h) (hi : ∀ r ∈ Icc t (t+n*h), Integrable (u r) μ)
    (hb : ∀ z, |Δ n h (fun r => u r z) t| ≤ w z * M) :
    |Δ n h (fun r => ∫ z, u r z ∂μ) t| ≤ (∫ z, w z ∂μ) * M := by
  rw [(diff_integral hh hi).2,← Real.norm_eq_abs,← integral_mul_const]
  exact norm_integral_le_of_norm_le (hw.mul_const M) (Eventually.of_forall
    fun z => by rw [Real.norm_eq_abs]; exact hb z)

end ChargeLimit.VacuumSign
