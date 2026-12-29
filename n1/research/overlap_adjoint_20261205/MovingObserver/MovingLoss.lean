import MovingVariance

/-! Charge irregular roots only to their true input sites.
Pass the remaining variance through the gradient inequality on the
closed low space, with the native wave unchanged. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

variable {n m : ℕ} {Ω : Type*} [Fintype Ω]
  (p : Site m → Site n × Ω → ℝ)
  (T : Site m → Site n × Ω → Fibre →ₗᵢ[ℂ] Fibre)

def spatial (S : Finset (Site n)) (x : Fine n) := ∑ t ∈ S, ‖site t x‖^2

theorem irregular_loss (b : ℝ)
    (hp : ∀ r a, 0 ≤ p r a)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1)
    (I : Finset (Site m)) (S : Finset (Site n))
    (hs : ∀ r ∈ I, ∀ a, p r a ≠ 0 → a.1 ∈ S)
    (x : Fine n) :
    b^4 * ∑ r ∈ I, variance p T x r ≤ spatial S x := by
  let g := fun t => if t ∈ S then ‖site t x‖^2 else (0 : ℝ)
  have hg (t) : 0 ≤ g t := by unfold g; split <;> positivity
  have he : spatial S x = ∑ t, g t := by
    simp only [g, spatial, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [he, ← column_identity p b hc g]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun r _ _ => sum_nonneg fun a _ => mul_nonneg (hp r a) (hg a.1)))
  apply sum_le_sum
  intro r hr
  refine le_trans (sub_le_self _ (sq_nonneg _)) (sum_le_sum ?_)
  intro a _
  by_cases h : p r a = 0
  · simp [h]
  · simp only [g,if_pos (hs r hr a h),le_refl]

theorem variance_budget (b : ℝ)
    (hp : ∀ r a, 0 ≤ p r a)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1)
    (I : Finset (Site m)) (S : Finset (Site n))
    (hs : ∀ r ∈ I, ∀ a, p r a ≠ 0 → a.1 ∈ S)
    (x : Fine n) {η C G δ ε : ℝ}
    (hS : spatial S x ≤ η * ‖x‖^2)
    (hR : b^4 * ∑ r ∈ Iᶜ, variance p T x r ≤
      C * (b^2 * G + b^4 * δ^2 * ‖x‖^2))
    (hC : 0 ≤ C)
    {g : ℝ} (hG : G ≤ g * ‖x‖^2)
    (ht : η + C * (b^2 * g + b^4 * δ^2) ≤ ε) :
    b^4 * (∑ r, variance p T x r) ≤ ε * ‖x‖^2 := by
  rw [← sum_add_sum_compl I, mul_add]
  refine (add_le_add ((irregular_loss p T b hp hc I S hs x).trans hS)
    (hR.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hG (sq_nonneg _)) _) hC))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  exact le_of_eq (by ring)

theorem low_retained (b σ : ℝ)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1)
    (x : Fine n) {ε : ℝ}
    (hv : b^4 * (∑ r, variance p T x r) ≤ ε * ‖x‖^2) :
    σ^2 * ((1-ε) * ‖x‖^2) ≤ ‖retained p T b σ x‖^2 := by
  linarith only [total_variance p T b σ hc x, mul_le_mul_of_nonneg_left hv (sq_nonneg σ)]

theorem moving_bound [NeZero n] (U : Config n) (b W μ ε : ℝ)
    (hb : 0 < b) (hμ : 0 ≤ μ) (he : 0 < ε)
    (hp : ∀ r a, 0 ≤ p r a) (hr : ∀ r, ∑ a, p r a = 1)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1)
    (hv : ∀ x, low U μ x = x → b^4 * (∑ r, variance p T x r) ≤ ε * ‖x‖^2) :
    (∀ x, low U μ x = x →
      Real.exp W / b * ((1-ε) * ‖x‖^2) ≤ ‖measured p T b W x‖^2 ∧
      (1-ε) * ‖x‖^2 ≤ ‖normalized (measured p T b W) x‖^2) ∧
    (∀ v, normalized (measured p T b W) v = 0 →
      (1-ε)*μ * ‖v‖^2 ≤ ‖dirac U v‖^2) ∧
    (∀ q τ, τ ≤ (1-ε)*μ → HiddenGap U (measured p T b W) q τ) := by
  have hs : 0 < wave b W := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hb)
  have ha := column_bound p T b (wave b W) hp hr hc
  have hl := fun x hx => low_retained p T b (wave b W) hc x (hv x hx)
  refine ⟨fun x hx => ⟨?_, gram_floor _ hs ha x (hl x hx)⟩, ?_,
    uncut_hidden U _ hμ hs he ha hl⟩
  · rw [← wave_sq b W hb]
    exact hl x hx
  · exact fun v hz => full_kinetic U _ hμ hs he ha hl v
      ((normalized_zero_iff (measured p T b W) v).mp hz)

#print axioms XuGap.MovingObserver.irregular_loss
#print axioms XuGap.MovingObserver.variance_budget
#print axioms XuGap.MovingObserver.low_retained
#print axioms XuGap.MovingObserver.moving_bound

end XuGap.MovingObserver
