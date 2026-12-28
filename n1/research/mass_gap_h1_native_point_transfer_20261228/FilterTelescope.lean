import D4Bridge.SquareTensor

/-! Finite telescoping before passing to the filter. The valid set for
each dyadic increment may depend on its index. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {I Y : Type*} [NormedAddCommGroup Y] {F : Filter I}

theorem finite_telescope (V : ℕ → I → Y) {A : ℝ}
    (hs : ∀ k, ∀ᶠ i in F, ‖V k i - V (k+1) i‖ ≤ A*(1/2:ℝ)^k) (m : ℕ) :
    ∀ᶠ i in F, ‖V 0 i‖ ≤ 2*A*(1 - (1/2:ℝ)^m) + ‖V m i‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    filter_upwards [ih, hs m] with i hi hk
    rw [pow_succ]
    linarith [norm_sub_norm_le (V m i) (V (m+1) i)]

theorem one_end (V : ℕ → I → Y) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ k, ∀ᶠ i in F, ‖V k i - V (k+1) i‖ ≤ A*(1/2:ℝ)^k)
    (ht : ∃ m, ∀ᶠ i in F, ‖V m i‖ ≤ 1) :
    ∀ᶠ i in F, ‖V 0 i‖ ≤ 2*A+1 := by
  obtain ⟨m,hm⟩ := ht
  filter_upwards [finite_telescope V hs m,hm] with i hi hb
  have h : 0 ≤ 2*A*(1/2:ℝ)^m := by positivity
  linarith

theorem two_ends (V : ℝ → I → Y) (X : I → Y) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (lo : ∀ k : ℕ, ∀ᶠ i in F, ‖V ((1/2:ℝ)^k) i - V ((1/2:ℝ)^(k+1)) i‖ ≤ A*(1/2:ℝ)^k)
    (hi : ∀ k : ℕ, ∀ᶠ i in F, ‖V (2^(k+1)) i - V (2^k) i‖ ≤ B*(1/2:ℝ)^k)
    (small : ∃ k : ℕ, ∀ᶠ i in F, ‖V ((1/2:ℝ)^k) i‖ ≤ 1)
    (large : ∃ k : ℕ, ∀ᶠ i in F, ‖X i - V (2^k) i‖ ≤ 1) :
    ∀ᶠ i in F, ‖X i‖ ≤ 2*(A+B+1) := by
  have h₁ := one_end (fun k => V ((1/2:ℝ)^k)) hA lo small
  have h₂ := one_end (fun k i => X i - V (2^k) i) hB (by
    intro k
    simp only [sub_sub_sub_cancel_left]
    exact hi k) large
  filter_upwards [h₁,h₂] with i h₁ h₂
  simp only [pow_zero] at h₁ h₂
  linarith [norm_sub_norm_le (X i) (V 1 i)]

#print axioms XuGap.NativeSchwartz.finite_telescope
#print axioms XuGap.NativeSchwartz.one_end
#print axioms XuGap.NativeSchwartz.two_ends
end XuGap.NativeSchwartz
