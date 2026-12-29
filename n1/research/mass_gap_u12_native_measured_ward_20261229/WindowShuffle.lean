import XuGap.WindowPrice

/-!
# A bound using just the uncut complementary words

All estimates hold after any linear reading. No norm or continuity is
required on the exterior algebra of the underlying microscopic fields.
-/

noncomputable section
namespace XuGap.Measured.Window

variable {I R E : Type*} [NormedField R] [AddCommGroup E] [Module R E]

theorem shuffle_bound (ω : E →ₗ[R] R) (l : List I)
    (A : List I → E →ₗ[R] E) (u : List I → E) {p : ℝ}
    (h : ∀ v w, List.Sublist v l → List.Sublist w l → ‖ω (A v (u w))‖ ≤ p) :
    ‖ω (shuffle A u l)‖ ≤ 2^l.length * p := by
  induction l generalizing A u with
  | nil =>
    simpa only [shuffle, List.length_nil, pow_zero, one_mul] using
      h [] [] (List.Sublist.refl _) (List.Sublist.refl _)
  | cons i l ih =>
    rw [shuffle, map_add]
    have left := ih (fun k => A (i :: k)) u
      (fun v w hv hw => h (i :: v) w (hv.cons₂ i) (hw.cons i))
    have right := ih (grade A) (fun k => u (i :: k)) (by
      intro v w hv hw
      rw [grade_sign]
      split_ifs
      · exact h v (i :: w) (hv.cons i) (hw.cons₂ i)
      · rw [LinearMap.neg_apply, map_neg, norm_neg]
        exact h v (i :: w) (hv.cons i) (hw.cons₂ i))
    refine (norm_add_le _ _).trans ((add_le_add left right).trans_eq ?_)
    rw [List.length_cons, pow_succ]
    ring

variable (T : I → E →ₗ[R] E) (b : I → I → R) (x : E) (ω : E →ₗ[R] R)

/-- Subtract h from the pair entry, preserving every singleton and every
remaining incidence. The two subtractions use the same uncut list. -/
def cut (h : I → I → R) (l : List I) : R :=
  ω (packet T (fun i j => b i j - h i j) l x)

theorem cut_empty (l : List I) :
    cut T b x ω (fun _ _ => 0) l = ω (packet T b l x) := by
  simp only [cut, sub_zero]

theorem cut_compare (a c : I → I → R) (l : List I)
    {M e W : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e)
    (ha : ∀ i j, ‖a i j‖ ≤ M) (hc : ∀ i j, ‖c i j‖ ≤ M)
    (hd : ∀ i j, ‖a i j-c i j‖ ≤ e)
    (hw : ∀ k, List.Sublist k l → ‖ω (packet T b k x)‖ ≤ W) :
    ‖cut T b x ω a l - cut T b x ω c l‖ ≤
        2^l.length * (price M l.length * e * W) := by
  unfold cut
  rw [lower, lower, ← map_sub, ← shuffle_sub_left]
  apply shuffle_bound
  intro v w hv hw'
  rw [LinearMap.sub_apply, scalar_action, scalar_action, ← sub_smul, map_smul, smul_eq_mul,
    norm_mul]
  have h1 := pairs_cost (fun i j => -a i j) (fun i j => -c i j) hM he
    (fun i j => (norm_neg _).trans_le (ha i j)) (fun i j => (norm_neg _).trans_le (hc i j))
    (by intro i j; rw [neg_sub_neg, ← neg_sub, norm_neg]; exact hd i j) l.length v hv.length_le
  exact mul_le_mul h1.2 (hw w hw') (norm_nonneg _)
    (mul_nonneg (zero_le_one.trans (price_one hM _)) he)

/-- The small reference high entries cost the ordinary uncut envelope W.
The more expensive M and K multiply only the comparison error. -/
theorem cut_reduction (a c : I → I → R) (l : List I)
    {M e K W δ : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (ha : ∀ i j, ‖a i j‖ ≤ M) (hc : ∀ i j, ‖c i j‖ ≤ M)
    (hd : ∀ i j, ‖a i j-c i j‖ ≤ e) (hsmall : ∀ i j, ‖c i j‖ ≤ δ)
    (hk : ∀ k, List.Sublist k l → ‖ω (packet T b k x)‖ ≤ K)
    (hw : ∀ k, List.Sublist k l → ‖ω (packet T b k x)‖ ≤ W) :
    ‖cut T b x ω a l - ω (packet T b l x)‖ ≤
        2^l.length * (price M l.length * e * K) +
        2^l.length * (price 1 l.length * δ * W) := by
  have expense := cut_compare T b x ω a c l hM he ha hc hd hk
  have cheap := cut_compare T b x ω c (fun _ _ => 0) l zero_le_one hδ
    (fun i j => (hsmall i j).trans hδ')
    (by intro i j; rw [norm_zero]; exact zero_le_one)
    (by intro i j; rw [sub_zero]; exact hsmall i j) hw
  rw [cut_empty] at cheap
  rw [← sub_add_sub_cancel (cut T b x ω a l) (cut T b x ω c l) (ω (packet T b l x))]
  exact (norm_add_le _ _).trans (add_le_add expense cheap)

#print axioms XuGap.Measured.Window.shuffle_bound
#print axioms XuGap.Measured.Window.cut
#print axioms XuGap.Measured.Window.cut_empty
#print axioms XuGap.Measured.Window.cut_compare
#print axioms XuGap.Measured.Window.cut_reduction

end XuGap.Measured.Window
