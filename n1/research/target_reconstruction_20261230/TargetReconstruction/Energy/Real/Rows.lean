import TargetReconstruction.Statements.EnergyReal
import TargetReconstruction.EnergyFloor.Selection
import TargetReconstruction.Energy.Real.Data

/-!
The anchored rows of the floor selection satisfy the real slope hypotheses.
We use the floor and twist to bound both partitions from below, then read the
two slope bounds and differentiability of the quotient at each anchor.
-/

namespace TargetReconstruction.Energy.RealRows
open Set Filter Complex
open Floor (Priced rows readRow anchor anchor_valid anchor_step anchor_eventual original_at)

variable {X : Model} {N₀ : ℕ}

private theorem inBall (h : X.GoodReal) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : (x : ℂ) ∈ Metric.ball (0 : ℂ) X.R := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.lo.trans hx.1)]
  linarith [hx.2, h.hi, h.R]

private theorem norm_FP (h : X.GoodReal) (i N : ℕ) {δ : ℝ} (hδ : δ ∈ Icc X.lo X.hi) : ‖X.FP i N δ‖ = (X.FP i N δ).re := by
  obtain ⟨-, -, e, p, -⟩ := h.real i N δ hδ
  rw [← Complex.abs_re_eq_norm.2 e, abs_of_nonneg p]

theorem kpos (h : X.GoodReal) : 0 < X.k := by
  rcases Nat.eq_zero_or_pos X.k with e | e
  · have h1 := h.volume 0
    rw [e, Nat.add_zero] at h1
    linarith [h.one 0]
  · exact e

/-- A lower bound for `Z_P` at couplings that depend on the cutoff gives, for late cutoffs, half of it for both functions at one coupling. -/
private theorem simultaneous (h : X.GoodReal) {i : ℕ} {b : ℝ} (pos : 0 < b) (low : ∀ᶠ N in atTop, ∃ y ∈ Icc X.lo X.hi, b ≤ (X.FP i N y).re) :
    ∀ᶠ N in atTop, ∃ y ∈ Icc X.lo X.hi, b / 2 ≤ (X.FP i N y).re ∧ b / 2 ≤ (X.F i N y).re := by
  by_contra miss
  obtain ⟨c, hc, hn⟩ := extraction_of_frequently_atTop ((not_eventually.mp miss).and_eventually low)
  choose x hx high using fun n => (hn n).2
  obtain ⟨M, bound⟩ := h.size
  obtain ⟨d, hd, G, hG⟩ := Recon.Family.montel X.R (fun _ n => X.FP i (c n)) (fun _ => Real.exp (M * X.V i)) h.R
    (fun _ n => ⟨(bound i (c n)).2.1, fun z hz => ((bound i (c n)).2.2 z hz).2⟩)
  obtain ⟨y, hy, ty⟩ := Recon.FamLim.limit (fun n => x (d n)) (fun n => hx (d n))
  have mem := inBall h hy
  have gy : b ≤ ‖G 0 y‖ :=
    ge_of_tendsto' (Recon.FamLim.moving (hG 0).2 (hG 0).1 mem ty).norm fun n => (high (d n)).trans_eq (norm_FP h _ _ (hx (d n))).symm
  have near := ((hG 0).2.tendsto_at mem).norm.eventually (lt_mem_nhds (show 3 * b / 4 < ‖G 0 y‖ by linarith))
  obtain ⟨n, h1, h2⟩ := (near.and ((hc.comp hd).tendsto_atTop.eventually (h.twist i y hy (b / 4) (by linarith)))).exists
  change 3 * b / 4 < ‖X.FP i (c (d n)) y‖ at h1
  rw [norm_FP h _ _ hy] at h1
  simp only [Function.comp_apply] at h2
  exact (hn (d n)).1 ⟨y, hy, by linarith, by linarith⟩

/-- One lower bound works for all retained periods after a period-dependent cutoff. -/
private theorem priced (h : X.GoodReal) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ᶠ N in atTop, Priced X A i N := by
  obtain ⟨a, low⟩ := h.floor
  refine ⟨|a| + 1, by positivity, fun i => (simultaneous h (Real.exp_pos _) (low i)).mono fun N hN => ?_⟩
  obtain ⟨y, hy, p, f⟩ := hN
  have v := h.one (i * X.k)
  have cost : Real.exp (-((|a| + 1) * X.V (i * X.k))) ≤ Real.exp (-(a * X.V (i * X.k))) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_left two (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [le_abs_self a]
  exact ⟨y, hy, cost.trans p, cost.trans f⟩

private theorem volume_mono (h : X.GoodReal) : Monotone fun i => X.V (i * X.k) :=
  monotone_nat_of_le_succ fun i => by
    rw [Nat.succ_mul]
    linarith [h.volume (i * X.k), h.one (i * X.k)]

/-- Both lower bounds of the family `rows`, at all pairs. -/
private theorem high (h : X.GoodReal) {A : ℝ} (hA : 0 ≤ A) (base : ∀ N, Priced X A 0 (N + N₀)) (i N : ℕ) :
    ∃ y ∈ Icc X.lo X.hi, Real.exp (-(A * X.V (i * X.k))) ≤ ‖(rows X (fun i N => Priced X A i (N + N₀)) N₀).FP i N y‖ ∧
      Real.exp (-(A * X.V (i * X.k))) ≤ ‖(rows X (fun i N => Priced X A i (N + N₀)) N₀).F i N y‖ := by
  obtain ⟨le, y, hy, p, f⟩ := anchor_valid (G := fun i N => Priced X A i (N + N₀)) base X.K i N
  have cost := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (volume_mono h le) hA))
  exact ⟨y, hy, (cost.trans p).trans (Complex.re_le_norm _), (cost.trans f).trans (Complex.re_le_norm _)⟩

/-- **The family `rows` has the hypotheses of the selection.** -/
theorem facts (h : X.GoodReal) : ∃ (G : ℕ → ℕ → Prop) (N₀ : ℕ), (∀ i, ∀ᶠ N in atTop, G i N) ∧ RealSlopes.RealData (rows X G N₀).slope := by
  obtain ⟨A, hA, ev⟩ := priced h
  obtain ⟨N₀, early⟩ := eventually_atTop.1 (ev 0)
  have base : ∀ N, Priced X A 0 (N + N₀) := fun N => early _ (Nat.le_add_left _ _)
  have good : ∀ i, ∀ᶠ N in atTop, Priced X A i (N + N₀) := fun i => (tendsto_add_atTop_nat N₀).eventually (ev i)
  refine ⟨fun i N => Priced X A i (N + N₀), N₀, good, {
    R := h.R
    lo := h.lo
    hi := h.hi
    C₁ := h.C₁
    space := h.space
    kpos := Nat.zero_lt_one
    volume_one := fun i => h.one _
    volume_step := fun i => ?_
    size := ?_
    point := ⟨A, fun i N => ?_⟩
    real := fun i N => h.real _ _
    ratio := fun i N => h.ratio _ _
    twist := fun i δ hδ ε hε => ?_
    magnetic := ⟨A, fun i N => (high h hA base i N).imp fun y hy => ⟨hy.1, hy.2.1⟩⟩
    smooth := fun i N => h.smooth _ _
    rate := ?_
    same := fun i N => ?_
    shift := fun i N δ hδ => ?_
    sign := fun B ε hε => ?_ }⟩
  · change 2 * X.V (i * X.k) ≤ X.V ((i + 1) * X.k)
    rw [Nat.succ_mul]
    linarith [h.volume (i * X.k), h.one (i * X.k)]
  · obtain ⟨M, hM⟩ := h.size
    refine ⟨|M|, fun i N => ?_⟩
    have le := (anchor_valid (G := fun i N => Priced X A i (N + N₀)) base X.K i N).1
    obtain ⟨d, d', hb⟩ := hM ((anchor (fun i N => Priced X A i (N + N₀)) X.K i N).1 * X.k) ((anchor (fun i N => Priced X A i (N + N₀)) X.K i N).2 + N₀)
    refine ⟨d, d', fun z hz => ?_⟩
    have cost := Real.exp_le_exp.2 (mul_le_mul (le_abs_self M) (volume_mono h le) (zero_le_one.trans (h.one _)) (abs_nonneg M))
    exact ⟨(hb z hz).1.trans cost, (hb z hz).2.trans cost⟩
  · obtain ⟨y, hy, -, f⟩ := high h hA base i N
    exact ⟨y, by rw [abs_of_nonneg (h.lo.trans hy.1)]; exact hy.2.trans h.hi, f⟩
  · filter_upwards [anchor_eventual good X.K i, (tendsto_add_atTop_nat N₀).eventually (h.twist (i * X.k) δ hδ ε hε)] with N hn ht
    simp only [Model.slope, rows, readRow, hn]
    exact ht
  · obtain ⟨c, hc, D, H⟩ := h.rate
    exact ⟨c, hc, D, fun i N => H _ _⟩
  · change readRow _ X.K X.k N₀ X.q (i + 1) N = readRow _ X.K X.k N₀ X.q i (N + X.K)
    unfold readRow
    rcases anchor_step (fun i N => Priced X A i (N + N₀)) X.K i N with ⟨a, b⟩ | a
    · rw [a, b]
      simp only [Nat.succ_mul]
      rw [h.same, Nat.add_right_comm]
    · rw [a]
  · change ∃ δ' ∈ Icc (δ - X.C₁) δ, (readRow _ X.K X.k N₀ X.b (i + 1) N δ).re = (readRow _ X.K X.k N₀ X.b i (N + X.K) δ').re
    unfold readRow
    rcases anchor_step (fun i N => Priced X A i (N + N₀)) X.K i N with ⟨a, b⟩ | a
    · rw [a, b]
      simp only [Nat.succ_mul]
      rw [Nat.add_right_comm N X.K N₀]
      exact h.shift _ _ δ hδ
    · rw [a]
      exact ⟨δ, ⟨sub_le_self _ h.C₁.le, le_rfl⟩, rfl⟩
  · have hk : Tendsto (fun i => i * X.k) atTop atTop := tendsto_id.atTop_mul_const' (kpos h)
    filter_upwards [hk.eventually (h.sign B ε hε)] with i hi δ hδ c hc H r e a
    exact hi δ hδ _ (fun _ _ l => Nat.add_lt_add_right (hc l) _) H r e (original_at good hc (Model.at_slope.1 a))

end TargetReconstruction.Energy.RealRows
