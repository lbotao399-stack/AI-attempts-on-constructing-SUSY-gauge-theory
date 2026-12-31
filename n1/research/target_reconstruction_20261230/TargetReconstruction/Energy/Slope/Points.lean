import TargetReconstruction.Statements.EnergySlope
import TargetReconstruction.Energy.Slope.ThreeLines

/-!
# The two lower bounds at one coupling, from `GoodNoGrowth`

`point` (for `Z_A`) and `magnetic` (for `Z_P`): in every box, at every cutoff, there is a coupling at which the partition function is at least `e^{-A V}`. Both are one induction in the period, `induct`: the first `k` boxes start it; a larger box is a
smaller box at a coupling that is shifted by at most `C₁`, and the inequality of three lines gives the lost length back.

Source: `overlap_energy_selection_20261231/SlopeSelection/Magnetic.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra) and `reconstruction_leaves_20261230/Recon/Proof/OnePoint.lean`, both Lean 4.19, on main. Here for the model of `EnergyInputs.lean`, with the comparison
`scalar` in place of the partition functions of the lattice, and with one induction for both functions.
-/

namespace TargetReconstruction.Energy.Slope
noncomputable section
open Set Filter Complex
open scoped Topology

variable {X : Model}

theorem inBall (h : X.GoodNoGrowth) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : (x : ℂ) ∈ Metric.ball (0 : ℂ) X.R := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.lo.trans hx.1)]
  linarith [hx.2, h.hi, h.R]

theorem volume_pos (h : X.GoodNoGrowth) (i : ℕ) : 0 < X.V i := zero_lt_one.trans_le (h.one i)

theorem kpos (h : X.GoodNoGrowth) : 0 < X.k := by
  rcases Nat.eq_zero_or_pos X.k with e | e
  · have h1 := h.volume 0
    rw [e] at h1
    have := h.one 0
    simp only [add_zero] at h1
    linarith
  · exact e

theorem volume_step (h : X.GoodNoGrowth) (i : ℕ) : 2 * X.V i ≤ X.V (i + X.k) := by
  linarith [h.volume i, h.one i]

/-- The upper bound of the slope of the bare coupling comes from the bound of its derivative. -/
theorem rate (h : X.GoodNoGrowth) : ∃ c > 0, ∃ D : ℝ, ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi,
    x ≤ y → c * (y - x) ≤ (X.b i N y).re - (X.b i N x).re ∧ (X.b i N y).re - (X.b i N x).re ≤ D * (y - x) := by
  obtain ⟨c, hc, low⟩ := h.rate
  obtain ⟨D, hD⟩ := h.coupling
  refine ⟨c, hc, D, fun i N x hx y hy hxy => ⟨low i N x hx y hy hxy, ?_⟩⟩
  have key := (convex_ball (0 : ℂ) X.R).norm_image_sub_le_of_norm_deriv_le (f := X.b i N) (C := D)
    (fun z hz => (hD i N).1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)) (hD i N).2 (inBall h hx) (inBall h hy)
  have e : ‖(y : ℂ) - x‖ = y - x := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hxy)]
  rw [e] at key
  rw [← Complex.sub_re]
  exact (Complex.re_le_norm _).trans key

/-- Every coupling `δ'` of the box `(i, N + K)` in the shorter interval is reached from a coupling `δ` of the box `(i + k, N)`. -/
theorem reach (h : X.GoodNoGrowth) (i N : ℕ) {δ' : ℝ} (hδ' : δ' ∈ Icc (X.lo + X.C₁) (X.hi - X.C₁)) :
    ∃ δ ∈ Icc δ' (δ' + X.C₁), (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re := by
  obtain ⟨c, hc, D, hr⟩ := rate h
  have h0 := h.C₁
  have sub : Icc δ' (δ' + X.C₁) ⊆ Icc X.lo X.hi := fun y hy => ⟨by linarith [hδ'.1, hy.1], by linarith [hδ'.2, hy.2]⟩
  have mono : ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → (X.b i N x).re ≤ (X.b i N y).re := fun i N x hx y hy hxy => by
    have := (hr i N x hx y hy hxy).1
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 hxy)]
  obtain ⟨_, hB⟩ := h.coupling
  have cont : ContinuousOn (fun δ : ℝ => (X.b (i + X.k) N δ).re) (Icc δ' (δ' + X.C₁)) :=
    Complex.continuous_re.comp_continuousOn ((hB (i + X.k) N).1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y hy => inBall h (sub hy))
  have mem : δ' ∈ Icc X.lo X.hi := sub ⟨le_rfl, by linarith⟩
  obtain ⟨a, ha, ea⟩ := h.shift i N δ' ⟨hδ'.1, mem.2⟩
  obtain ⟨b, hb, eb⟩ := h.shift i N (δ' + X.C₁) ⟨by linarith [hδ'.1], by linarith [hδ'.2]⟩
  have low : (X.b (i + X.k) N δ').re ≤ (X.b i (N + X.K) δ').re := ea ▸ mono _ _ a ⟨by linarith [ha.1, hδ'.1], ha.2.trans mem.2⟩ δ' mem ha.2
  have high : (X.b i (N + X.K) δ').re ≤ (X.b (i + X.k) N ((δ' + X.C₁ : ℝ) : ℂ)).re :=
    eb ▸ mono _ _ δ' mem b ⟨by linarith [hb.1, hδ'.1], by linarith [hb.2, hδ'.2]⟩ (by linarith [hb.1])
  obtain ⟨δ, hδ, e⟩ := intermediate_value_Icc (by linarith : δ' ≤ δ' + X.C₁) cont ⟨low, high⟩
  exact ⟨δ, hδ, e⟩

/-- **The induction in the period**, for a family `G` with the bound of `size`, which is not small in the first `k` boxes at the midpoint and compares two boxes of the same lattice. -/
theorem induct (h : X.GoodNoGrowth) (G : ℕ → ℕ → ℂ → ℂ) {M₀ η₀ c : ℝ} (hc : 0 < c)
    (diff : ∀ i N, DifferentiableOn ℂ (G i N) (Metric.ball 0 X.R)) (bound : ∀ i N, ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖G i N z‖ ≤ Real.exp (M₀ * X.V i))
    (first : ∀ i < X.k, ∀ N, c ≤ ‖G i N (((X.lo + X.hi) / 2 : ℝ) : ℂ)‖)
    (compare : ∀ i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∀ δ' ∈ Icc (δ - X.C₁) δ, (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re →
      ‖G i (N + X.K) δ'‖ ≤ Real.exp (η₀ * X.V (i + X.k)) * ‖G (i + X.k) N δ‖) :
    ∃ A : ℝ, ∀ i N, ∃ y ∈ Icc X.lo X.hi, Real.exp (-(A * X.V i)) ≤ ‖G i N y‖ := by
  have R0 := h.R
  have lo0 := h.lo
  have hiR := h.hi
  have h0 := h.C₁
  have hI := h.space
  obtain ⟨m, hm⟩ : ∃ m, m = (X.lo + X.hi) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (X.hi - X.lo) / 2 - X.C₁ := ⟨_, rfl⟩
  rw [← hm] at first
  obtain ⟨M, hM, M0⟩ : ∃ M, M₀ ≤ M ∧ 0 ≤ M := ⟨max M₀ 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨η, hη, η0⟩ : ∃ η, η₀ ≤ η ∧ 0 ≤ η := ⟨max η₀ 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨A, A0, A1⟩ : ∃ A, -Real.log c ≤ A ∧ 4 * (M + η) + 1 ≤ A := ⟨max (-Real.log c) (4 * (M + η) + 1), le_max_left _ _, le_max_right _ _⟩
  suffices H : ∀ i N, ∃ y : ℝ, |y - m| ≤ r ∧ Real.exp (-(A * X.V i)) ≤ ‖G i N y‖ by
    refine ⟨A, fun i N => ?_⟩
    obtain ⟨y, hy, e⟩ := H i N
    obtain ⟨b1, b2⟩ := abs_le.1 hy
    exact ⟨y, ⟨by linarith, by linarith⟩, e⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro N
  rcases lt_or_ge i X.k with hi | hi
  · refine ⟨m, by rw [sub_self, abs_zero]; linarith, le_trans ?_ (first i hi N)⟩
    rw [← Real.le_log_iff_exp_le hc]
    nlinarith [h.one i]
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨δ', hδ', e'⟩ := ih i' (by have := kpos h; omega) (N + X.K)
    obtain ⟨b1, b2⟩ := abs_le.1 hδ'
    obtain ⟨δ, hδ, eβ⟩ := reach h i' N (δ' := δ') ⟨by linarith, by linarith⟩
    have W1 := h.one (i' + X.k)
    have W2 := h.volume i'
    have low : Real.exp (-(η * X.V (i' + X.k) + A * X.V i')) ≤ ‖G (i' + X.k) N δ‖ := by
      have s := compare i' N δ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ δ' ⟨by linarith [hδ.2], hδ.1⟩ eβ
      have s' : Real.exp (-(A * X.V i')) ≤ Real.exp (η * X.V (i' + X.k)) * ‖G (i' + X.k) N δ‖ := e'.trans (s.trans (by gcongr))
      calc _ = Real.exp (-(η * X.V (i' + X.k))) * Real.exp (-(A * X.V i')) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(η * X.V (i' + X.k))) * (Real.exp (η * X.V (i' + X.k)) * ‖G (i' + X.k) N δ‖) := by gcongr
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp
    by_contra hcon
    have con : ∀ y : ℝ, |y - m| ≤ r → ‖G (i' + X.k) N y‖ < Real.exp (-(A * X.V (i' + X.k))) := fun y hy => not_le.1 fun h => hcon ⟨y, hy, h⟩
    set W := X.V (i' + X.k)
    have up := three_lines (D := G (i' + X.k) N) (R := X.R) (m := m) (r := r) (b := Real.exp (-(A * W))) (B := Real.exp (M * W)) (diff _ N)
      (by linarith) (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith))
      (fun z hz => (bound _ N z hz).trans (Real.exp_le_exp.2 (by gcongr)))
      (fun y hy => (con y hy).le) (x := δ) (abs_le.2 ⟨by linarith [hδ.1], by linarith [hδ.2]⟩)
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at up
    have := Real.exp_le_exp.1 (low.trans up)
    nlinarith

theorem norm_F (h : X.GoodNoGrowth) (i N : ℕ) {δ : ℝ} (hδ : δ ∈ Icc X.lo X.hi) : ‖X.F i N δ‖ = (X.F i N δ).re := by
  obtain ⟨e, p, -⟩ := h.real i N δ hδ
  rw [← Complex.abs_re_eq_norm.2 e, abs_of_pos p]

theorem norm_FP (h : X.GoodNoGrowth) (i N : ℕ) {δ : ℝ} (hδ : δ ∈ Icc X.lo X.hi) : ‖X.FP i N δ‖ = (X.FP i N δ).re := by
  obtain ⟨-, -, e, p, -⟩ := h.real i N δ hδ
  rw [← Complex.abs_re_eq_norm.2 e, abs_of_nonneg p]

theorem ratio_mul (h : X.GoodNoGrowth) (i N : ℕ) {δ : ℝ} (hδ : δ ∈ Icc X.lo X.hi) : X.rat i N δ * (X.F i N δ).re = (X.FP i N δ).re := by
  rw [h.ratio i N δ hδ, div_mul_cancel₀ _ (h.real i N δ hδ).2.1.ne']

/-- **The lower bound for `Z_P`**, in all boxes. -/
theorem magnetic (h : X.GoodNoGrowth) : ∃ A : ℝ, ∀ i N, ∃ y ∈ Icc X.lo X.hi, Real.exp (-(A * X.V i)) ≤ ‖X.FP i N y‖ := by
  obtain ⟨M, hM⟩ := h.size
  obtain ⟨η, hη⟩ := h.scalar
  obtain ⟨A, hA⟩ := h.small
  have h0 := h.C₁
  have hI := h.space
  have mid : (X.lo + X.hi) / 2 ∈ Icc X.lo X.hi := ⟨by linarith, by linarith⟩
  refine induct h X.FP (c := Real.exp (-A)) (Real.exp_pos _) (fun i N => (hM i N).2.1) (fun i N z hz => ((hM i N).2.2 z hz).2)
    (fun i hi N => (hA i hi N _ mid).trans (norm_FP h i N mid).ge) (η₀ := η) fun i N δ hδ δ' hδ' e => ?_
  have m1 : δ ∈ Icc X.lo X.hi := ⟨by linarith [hδ.1], hδ.2⟩
  have m2 : δ' ∈ Icc X.lo X.hi := ⟨by linarith [hδ.1, hδ'.1], hδ'.2.trans hδ.2⟩
  have same : X.rat (i + X.k) N δ = X.rat i (N + X.K) δ' := by simp only [Model.rat, h.same, e]
  have pos : 0 ≤ X.rat i (N + X.K) δ' := by
    rw [h.ratio _ _ _ m2]
    exact div_nonneg (h.real _ _ _ m2).2.2.2.1 (h.real _ _ _ m2).2.1.le
  rw [norm_FP h _ _ m1, norm_FP h _ _ m2, ← ratio_mul h _ _ m1, ← ratio_mul h _ _ m2, same]
  calc _ ≤ X.rat i (N + X.K) δ' * (Real.exp (η * X.V (i + X.k)) * (X.F (i + X.k) N δ).re) := by gcongr; exact hη i N δ hδ δ' hδ' e
    _ = _ := by ring

/-- The first boxes for `Z_A`: `small` and `twist` for large cutoffs, `0 < Z_A` for the finitely many others. -/
theorem first_boxes (h : X.GoodNoGrowth) {m : ℝ} (hm : m ∈ Icc X.lo X.hi) : ∃ c > 0, ∀ i < X.k, ∀ N, c ≤ ‖X.F i N m‖ := by
  obtain ⟨A, hA⟩ := h.small
  have one : ∀ i, ∃ c > 0, i < X.k → ∀ N, c ≤ ‖X.F i N m‖ := by
    intro i
    by_cases hi : i < X.k
    · obtain ⟨N₀, h0⟩ := eventually_atTop.1 (h.twist i m hm (Real.exp (-A) / 2) (by positivity))
      obtain ⟨c, hc, H⟩ := exists_pos_le (f := fun N => ‖X.F i N m‖) (fun N => by simp only [norm_F h i N hm]; exact (h.real i N m hm).2.1) N₀
      refine ⟨min c (Real.exp (-A) / 2), lt_min hc (by positivity), fun _ N => ?_⟩
      rcases lt_or_ge N N₀ with hN | hN
      · exact (min_le_left _ _).trans (H N hN)
      · refine (min_le_right _ _).trans ?_
        rw [norm_F h i N hm]
        linarith [h0 N hN, hA i hi N m hm]
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  choose c hc H using one
  obtain ⟨d, hd, H'⟩ := exists_pos_le hc X.k
  exact ⟨d, hd, fun i hi N => (H' i hi).trans (H i hi N)⟩

/-- **The lower bound for `Z_A`**, in all boxes. -/
theorem point (h : X.GoodNoGrowth) : ∃ A : ℝ, ∀ i N, ∃ y : ℝ, |y| ≤ X.R / 8 ∧ Real.exp (-(A * X.V i)) ≤ ‖X.F i N y‖ := by
  obtain ⟨M, hM⟩ := h.size
  obtain ⟨η, hη⟩ := h.scalar
  have h0 := h.C₁
  have hI := h.space
  obtain ⟨c, hc, first⟩ := first_boxes h (m := (X.lo + X.hi) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨A, hA⟩ := induct h X.F hc (fun i N => (hM i N).1) (fun i N z hz => ((hM i N).2.2 z hz).1) first (η₀ := η) fun i N δ hδ δ' hδ' e => by
    rw [norm_F h _ _ ⟨by linarith [hδ.1], hδ.2⟩, norm_F h _ _ ⟨by linarith [hδ.1, hδ'.1], hδ'.2.trans hδ.2⟩]
    exact hη i N δ hδ δ' hδ' e
  refine ⟨A, fun i N => ?_⟩
  obtain ⟨y, hy, e⟩ := hA i N
  exact ⟨y, by rw [abs_of_nonneg (h.lo.trans hy.1)]; exact hy.2.trans h.hi, e⟩

end
end TargetReconstruction.Energy.Slope
