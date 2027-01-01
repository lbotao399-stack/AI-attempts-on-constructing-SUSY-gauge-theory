import TargetReconstruction.Energy.Family.Data

/-!
# The retained rows of a sequence of schedules

The floor gives a lower bound for both partition functions only from a cutoff `N₀ l i` on, which depends on the schedule and on the period. The row `(l, i)` is therefore read at the cutoff `max N (N₀ l i)`. Then all bounds hold at every cutoff with the constants of the family, and for `N₀ l i ≤ N` nothing has changed. The step between two schedules holds for late cutoffs.
-/

namespace TargetReconstruction.Energy
noncomputable section
open Set Filter Complex
open scoped Topology

/-- The periods `i * k`, each read from its first good cutoff on. -/
def Family.rows (X : Family) (N₀ : ℕ → ℕ → ℕ) : Family where
  R := X.R
  lo := X.lo
  hi := X.hi
  C₁ := X.C₁
  k := 1
  K := X.K
  V i := X.V (i * X.k)
  F l i N := X.F l (i * X.k) (max N (N₀ l i))
  FP l i N := X.FP l (i * X.k) (max N (N₀ l i))
  b l i N := X.b l (i * X.k) (max N (N₀ l i))
  q l i N := X.q l (i * X.k) (max N (N₀ l i))

namespace FamilyRows

variable {X : Family} {N₀ : ℕ → ℕ → ℕ}

theorem late (n : ℕ) : ∀ᶠ N in atTop, max N n = N :=
  (eventually_ge_atTop n).mono fun _ h => max_eq_left h

/-- The rows and the family have the same limits along the same cutoffs. -/
theorem original_at {δ : ℝ} {l i : ℕ} {c : ℕ → ℕ} (hc : StrictMono c) {H r e : ℝ}
    (a : ((X.rows N₀).slice l).At δ i c H r e) : (X.slice l).At δ (i * X.k) c H r e := by
  have h := hc.tendsto_atTop.eventually (late (N₀ l i))
  refine ⟨a.pos, a.vacuum.congr' ?_, a.ratio.congr' ?_, a.energy.congr' ?_⟩ <;> filter_upwards [h] with n hn
  · simp only [Family.slice, Family.rows, hn]
  · simp only [Model.rat, Family.slice, Family.rows, hn]
  · simp only [Model.en, Family.slice, Family.rows, hn]

private theorem inBall (h : X.Good) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : (x : ℂ) ∈ Metric.ball (0 : ℂ) X.R := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.lo.trans hx.1)]
  linarith [hx.2, h.hi, h.R]

private theorem norm_FP (h : X.Good) (l i N : ℕ) {δ : ℝ} (hδ : δ ∈ Icc X.lo X.hi) : ‖X.FP l i N δ‖ = (X.FP l i N δ).re := by
  obtain ⟨-, -, e, p, -⟩ := h.real l i N δ hδ
  rw [← Complex.abs_re_eq_norm.2 e, abs_of_nonneg p]

theorem kpos (h : X.Good) : 0 < X.k := by
  rcases Nat.eq_zero_or_pos X.k with e | e
  · have h1 := h.volume 0
    rw [e, Nat.add_zero] at h1
    linarith [h.one 0]
  · exact e

/-- A lower bound for `Z_P` at couplings that depend on the cutoff gives, for late cutoffs, half of it for both functions at one coupling. -/
private theorem simultaneous (h : X.Good) {l i : ℕ} {b : ℝ} (pos : 0 < b) (low : ∀ᶠ N in atTop, ∃ y ∈ Icc X.lo X.hi, b ≤ (X.FP l i N y).re) :
    ∀ᶠ N in atTop, ∃ y ∈ Icc X.lo X.hi, b / 2 ≤ (X.FP l i N y).re ∧ b / 2 ≤ (X.F l i N y).re := by
  by_contra miss
  obtain ⟨c, hc, hn⟩ := extraction_of_frequently_atTop ((not_eventually.mp miss).and_eventually low)
  choose x hx high using fun n => (hn n).2
  obtain ⟨M, bound⟩ := h.size
  obtain ⟨d, hd, G, hG⟩ := Recon.Family.montel X.R (fun _ n => X.FP l i (c n)) (fun _ => Real.exp (M * X.V i)) h.R
    (fun _ n => ⟨(bound l i (c n)).2.1, fun z hz => ((bound l i (c n)).2.2 z hz).2⟩)
  obtain ⟨y, hy, ty⟩ := Recon.FamLim.limit (fun n => x (d n)) (fun n => hx (d n))
  have mem := inBall h hy
  have gy : b ≤ ‖G 0 y‖ :=
    ge_of_tendsto' (Recon.FamLim.moving (hG 0).2 (hG 0).1 mem ty).norm fun n => (high (d n)).trans_eq (norm_FP h _ _ _ (hx (d n))).symm
  have near := ((hG 0).2.tendsto_at mem).norm.eventually (lt_mem_nhds (show 3 * b / 4 < ‖G 0 y‖ by linarith))
  obtain ⟨n, h1, h2⟩ := (near.and ((hc.comp hd).tendsto_atTop.eventually (h.twist l i y hy (b / 4) (by linarith)))).exists
  change 3 * b / 4 < ‖X.FP l i (c (d n)) y‖ at h1
  rw [norm_FP h _ _ _ hy] at h1
  simp only [Function.comp_apply] at h2
  exact (hn (d n)).1 ⟨y, hy, by linarith, by linarith⟩

/-- One lower bound for all schedules and all retained periods, from a cutoff on that depends on both. -/
private theorem priced (h : X.Good) : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop,
    ∃ y ∈ Icc X.lo X.hi, Real.exp (-(A * X.V (i * X.k))) ≤ (X.FP l (i * X.k) N y).re ∧ Real.exp (-(A * X.V (i * X.k))) ≤ (X.F l (i * X.k) N y).re := by
  obtain ⟨a, low⟩ := h.floor
  refine ⟨|a| + 1, fun l i => (simultaneous h (Real.exp_pos _) (low l i)).mono fun N hN => ?_⟩
  obtain ⟨y, hy, p, f⟩ := hN
  have v := h.one (i * X.k)
  have cost : Real.exp (-((|a| + 1) * X.V (i * X.k))) ≤ Real.exp (-(a * X.V (i * X.k))) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_left two (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [le_abs_self a]
  exact ⟨y, hy, cost.trans p, cost.trans f⟩

/-- **The retained rows have the data of the selection.** -/
theorem facts (h : X.Good) : ∃ N₀ : ℕ → ℕ → ℕ, FamilyData (X.rows N₀) := by
  obtain ⟨A, ev⟩ := priced h
  choose N₀ good using fun l i => eventually_atTop.1 (ev l i)
  obtain ⟨M, hM⟩ := h.size
  obtain ⟨c, hc, D, hD⟩ := h.rate
  refine ⟨N₀, ⟨M, A, c, D, fun l => ?_⟩, fun l i => ?_⟩
  · have hk : Tendsto (fun i => i * X.k) atTop atTop := tendsto_id.atTop_mul_const' (kpos h)
    exact {
      R := h.R
      lo := h.lo
      hi := h.hi
      C₁ := h.C₁
      space := h.space
      kpos := Nat.zero_lt_one
      volume_one := fun i => h.one _
      volume_step := fun i => by
        change 2 * X.V (i * X.k) ≤ X.V ((i + 1) * X.k)
        rw [Nat.succ_mul]
        linarith [h.volume (i * X.k), h.one (i * X.k)]
      size := fun i N => hM l _ _
      point := fun i N => by
        obtain ⟨y, hy, -, f⟩ := good l i _ (le_max_right N _)
        exact ⟨y, by rw [abs_of_nonneg (h.lo.trans hy.1)]; exact hy.2.trans h.hi, f.trans (Complex.re_le_norm _)⟩
      real := fun i N => h.real l _ _
      ratio := fun i N => h.ratio l _ _
      twist := fun i δ hδ ε hε => by
        filter_upwards [late (N₀ l i), h.twist l (i * X.k) δ hδ ε hε] with N hn ht
        simp only [Model.slope, Family.slice, Family.rows, hn]
        exact ht
      magnetic := fun i N => by
        obtain ⟨y, hy, p, -⟩ := good l i _ (le_max_right N _)
        exact ⟨y, hy, p.trans (Complex.re_le_norm _)⟩
      smooth := fun i N => h.smooth l _ _
      cpos := hc
      rate := fun i N => hD l _ _
      sign := fun B ε hε => by
        filter_upwards [hk.eventually (h.sign l B ε hε)] with i hi δ hδ c hc H r e a
        exact hi δ hδ c hc H r e (original_at hc (Model.at_slope.1 a)) }
  · filter_upwards [late (N₀ l (i + 1)), (tendsto_add_atTop_nat X.K).eventually (late (N₀ (l + 1) i))] with N a b
    simp only [Family.rows, a, b, Nat.succ_mul]
    exact ⟨h.same l _ _, h.shift l _ _⟩

end FamilyRows
end
end TargetReconstruction.Energy
