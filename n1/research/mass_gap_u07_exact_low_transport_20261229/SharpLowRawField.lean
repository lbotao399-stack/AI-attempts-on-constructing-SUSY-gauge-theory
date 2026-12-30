import XuGap.SharpLowRawBorel
import XuGap.SharpLowRawPhysical
import XuGap.SharpSeaBounds

/-!
# The actual iterates as random fields

A common filter and step count determine both the output coefficients
and their pullback. The bounds for a successful reading and for a
failed one are different.
-/

noncomputable section
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n k : ℕ} {A : Type} [Fintype A]
    {p : Site k → Site n × A → ℝ}
    {T : Site k → Site n × A → Fibre →ₗᵢ[ℂ] Fibre}
    {b : ℝ} {F : Fine n →ₗ[ℂ] Fine n} (j : ℕ)

theorem raw_global (ha : Calibrated p b) (hf : ∀ x, ‖F x‖ ≤ ‖x‖) (x : Fine n) :
    ‖rawPath p T b F j x‖ ≤ Real.sqrt j * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact raw_path_cap T F j ha hf x

theorem Budget.raw_success {r L : ℝ} (h : Budget (retained p T b 1) F r)
    (ha : Calibrated p b) (hr : 0 < r) (hr' : r < 1)
    (hl : 0 ≤ L) (hk : 1 ≤ (1-r^2)*L^2) (x : Fine n) :
    ‖rawPath p T b F j x‖ ≤ L * ‖x‖ := by
  refine root_bound hr hr' hl hk x _ ?_
  have hs := h.iterate_cap (ha.contract T) (by nlinarith : r^2 ≤ 1) j (retained p T b 1 x)
  exact hs.trans (pow_le_pow_left₀ (norm_nonneg _) (ha.contract T x) 2)

variable {Ω : Type} [MeasurableSpace Ω]
    (p₀ : Ω → Site k → Site n × A → ℝ)
    (T₀ : Ω → Site k → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b₀ : ℝ) (W : Ω → ℝ) (F₀ : Ω → Fine n →ₗ[ℂ] Fine n)

theorem raw_fields
    (hp : ∀ r a, Measurable fun ω => p₀ ω r a)
    (ht : ∀ r a x i, Measurable fun ω => T₀ ω r a x i)
    (hw : Measurable W) (hf : Borel F₀) :
    Borel (fun ω => rawLift (p₀ ω) (T₀ ω) b₀ (W ω) (F₀ ω) j) ∧
    Borel (fun ω => rawPath (p₀ ω) (T₀ ω) b₀ (F₀ ω) j) := by
  have ha := paths_borel p₀ T₀ b₀ (fun _ => 1) hp ht measurable_const
  have hi := ha.iterated hf j
  have hs : Measurable (fun ω => (wave b₀ (W ω))⁻¹) :=
    ((Real.measurable_exp.comp (hw.div_const 2)).div_const (Real.sqrt b₀)).inv
  exact ⟨hi.weights hs,hi.comp ha⟩

#print axioms XuGap.SharpLow.raw_global
#print axioms XuGap.SharpLow.Budget.raw_success
#print axioms XuGap.SharpLow.raw_fields

end XuGap.SharpLow
