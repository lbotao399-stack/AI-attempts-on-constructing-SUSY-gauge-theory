import XuGap.Sprint110ChiralWindow

/-! Combining the spatial packing and scale estimates with the global
chiral obstruction. All assumptions on the extracted terms are local
shell estimates or the triangle inequality on their decomposition. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real

namespace XuGap.Sprint110

structure ShellData {α : Type*} (X : Finset α) (scalar : α → ℂ)
    (A D q : ℝ) (L : ℕ) where
  depth : ℕ
  r : ℕ → ℝ
  fee : ℕ → ℕ → α → ℝ
  pos : ∀ s, 0 < r s
  scales : ∀ s, (r s ^ 18)⁻¹ ≤ q ^ s
  nonneg : ∀ s n x, 0 ≤ fee s n x
  spatial : ∀ s n, ∃ code : {x // x ∈ X.filter (fun x => fee s n x ≠ 0)} →
    (Fin 15 → Fin (L * (1+n))), Function.Injective code
  cover : ∀ s n, ∀ x ∈ X, fee s n x ≠ 0 →
    fee s n x ≤ A * r s * (1 + (n : ℝ)) ^ 4 * exp (-(2 * n)) ∧
    r s ^ 19 ≤ D * (1 + (n : ℝ))
  decompose : ∑ x ∈ X, ‖scalar x‖ ≤
    ∑ s ∈ Ico 0 depth, ∑' n, ∑ x ∈ X, fee s n x

theorem ShellData.total {α : Type*} {X : Finset α} {scalar : α → ℂ}
    {A D q : ℝ} {L : ℕ} (data : ShellData X scalar A D q L)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hq : 0 ≤ q) (hq' : q < 1) :
    ∑ x ∈ X, ‖scalar x‖ ≤
      (L : ℝ)^15 * A * D * 20^20 * (1-exp (-(1/2)))⁻¹ * (q^0 / (1-q)) := by
  apply data.decompose.trans
  refine (scalar_levels (fun s n => ∑ x ∈ X, data.fee s n x)
    0 data.depth hq hq' (by positivity : 0 ≤ (L : ℝ)^15 * A * D * 20^20) ?_).2
  intro s _ n
  refine ⟨sum_nonneg (fun x _ => data.nonneg s n x), ?_⟩
  obtain ⟨code, hc⟩ := data.spatial s n
  have hcard := Fintype.card_le_of_injective code hc
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  have hp : ((X.filter (fun x => data.fee s n x ≠ 0)).card : ℝ) ≤
      (L : ℝ)^15 * (1 + (n : ℝ)) ^ 15 := by
    rw [← mul_pow]
    exact_mod_cast hcard
  have h := weighted_shell X n (data.fee s n) (fun _ => 0) hA hD
    (by positivity : 0 ≤ (L : ℝ)^15) (data.pos s) hp
    (fun x hx ha => ⟨(data.cover s n x hx ha).1, (data.cover s n x hx ha).2, Nat.cast_nonneg _⟩)
  simp only [zero_div, exp_zero, one_mul] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (data.scales s) (by positivity)) (by positivity)

/-- No convergence of the scalar coefficients or decay of mixed moments
is assumed. In particular the spatial codes are local to each shell. -/
theorem terminal_obstruction {Λ α ι : Type*} [MeasurableSpace Λ]
    {μ : Measure Λ} [IsProbabilityMeasure μ] [Infinite α] [DecidableEq ι]
    (v : Λ → ℂ) {c : ℂ} (hc : c ≠ 0) (hsq : ∀ᵐ l ∂μ, v l ^ 2 = c ^ 2)
    (hz : ∫ l, v l ∂μ = 0)
    (f g : α → ℕ × ℕ → Finset ι → ℂ) (S : Finset ι) (hS : S.card = 3 ∨ S.card = 5)
    (hf : ∀ x, ∀ T ⊆ S, Tendsto (fun l => f x l T) ordered
      (𝓝 (∫ l, (v l / c) ^ T.card ∂μ)))
    (hg : ∀ x, ∀ T ⊆ S, Tendsto (fun l => g x l T) ordered
      (𝓝 (∫ l, (v l / c) ^ (T.card+1) ∂μ)))
    (scalar : ℕ × ℕ → α → ℂ) {A D q : ℝ} {L : ℕ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hq : 0 ≤ q) (hq' : q < 1)
    (hs : ∀ X : Finset α, ∀ᶠ l in ordered, Nonempty (ShellData X (scalar l) A D q L))
    (B : ℝ) :
    ∃ X : Finset α, ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      B < ‖∑ x ∈ X, (jet (f x (i,j)) (g x (i,j)) S - scalar (i,j) x)‖ := by
  apply chiral_obstruction v hc hsq hz f g S hS hf hg scalar
    ((L : ℝ)^15 * A * D * 20^20 * (1-exp (-(1/2)))⁻¹ * (q^0 / (1-q))) _ B
  intro X
  filter_upwards [hs X] with l hl
  obtain ⟨data⟩ := hl
  exact data.total hA hD hq hq'

end XuGap.Sprint110

#print axioms XuGap.Sprint110.ShellData.total
#print axioms XuGap.Sprint110.terminal_obstruction
