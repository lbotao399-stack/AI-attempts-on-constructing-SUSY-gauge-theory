import TargetReconstruction.EnergyFloor.Anchor
import TargetReconstruction.EnergyFloor.Common
import TargetReconstruction.Energy.Slope.Selection

/-!
# The selection from one magnetic reading for each retained period

`rows X G N₀` is an auxiliary family: its periods are the retained ones `i k`, all cutoffs are shifted by `N₀`, and a pair that is not good is read at the first good pair on its diagonal. `N₀` is so large that every pair at the first
period is good. The family has the bounds `Facts` at all pairs, so `selection_of_facts` applies. At a fixed period it agrees with `X` for late cutoffs, so the limits are limits of `X` along the shifted cutoffs (`original_at`).

Port to Lean 4.32 of `n1/research/overlap_first_period_20261231/FirstPeriod/{Rows,Bounds,Model,Choice}.lean` (#2545, Guo Shaoyang). There the finitely many early cutoffs of the first period use `0 < Z_P`; here the shift by `N₀`
replaces this.
-/

namespace TargetReconstruction.Energy.Floor
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology

variable {X : Model} {G : ℕ → ℕ → Prop} {N₀ : ℕ}

def readRow {α : Type} (G : ℕ → ℕ → Prop) (K k N₀ : ℕ) (f : ℕ → ℕ → α) (i N : ℕ) : α := f ((anchor G K i N).1 * k) ((anchor G K i N).2 + N₀)

def rows (X : Model) (G : ℕ → ℕ → Prop) (N₀ : ℕ) : Model where
  R := X.R
  lo := X.lo
  hi := X.hi
  C₁ := X.C₁
  k := 1
  K := X.K
  V i := X.V (i * X.k)
  F := readRow G X.K X.k N₀ X.F
  FP := readRow G X.K X.k N₀ X.FP
  b := readRow G X.K X.k N₀ X.b
  q := readRow G X.K X.k N₀ X.q

theorem original_at (good : ∀ i, ∀ᶠ N in atTop, G i N) {δ : ℝ} {i : ℕ} {c : ℕ → ℕ} (hc : StrictMono c) {H r e : ℝ}
    (a : (rows X G N₀).At δ i c H r e) : X.At δ (i * X.k) (fun j => c j + N₀) H r e := by
  have late := hc.tendsto_atTop.eventually (anchor_eventual good X.K i)
  refine ⟨a.pos, a.vacuum.congr' ?_, a.ratio.congr' ?_, a.energy.congr' ?_⟩ <;> filter_upwards [late] with n hn
  · simp only [rows, readRow, hn]
  · simp only [Model.rat, rows, readRow, hn]
  · simp only [Model.en, rows, readRow, hn]

theorem volume_mono (h : X.GoodFloor) : Monotone fun i => X.V (i * X.k) :=
  monotone_nat_of_le_succ fun i => by
    rw [Nat.succ_mul]
    linarith [h.volume (i * X.k), h.one (i * X.k)]

/-- Both lower bounds of the family `rows`, at all pairs. -/
theorem high (h : X.GoodFloor) {A : ℝ} (hA : 0 ≤ A) (base : ∀ N, Priced X A 0 (N + N₀)) (i N : ℕ) :
    ∃ y ∈ Icc X.lo X.hi, Real.exp (-(A * X.V (i * X.k))) ≤ ‖(rows X (fun i N => Priced X A i (N + N₀)) N₀).FP i N y‖ ∧
      Real.exp (-(A * X.V (i * X.k))) ≤ ‖(rows X (fun i N => Priced X A i (N + N₀)) N₀).F i N y‖ := by
  obtain ⟨le, y, hy, p, f⟩ := anchor_valid (G := fun i N => Priced X A i (N + N₀)) base X.K i N
  have cost := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (volume_mono h le) hA))
  exact ⟨y, hy, (cost.trans p).trans_eq (norm_FP h _ _ hy).symm, (cost.trans f).trans_eq (norm_F h _ _ hy).symm⟩

/-- **The family `rows` has the hypotheses of the selection.** -/
theorem facts (h : X.GoodFloor) : ∃ (G : ℕ → ℕ → Prop) (N₀ : ℕ), (∀ i, ∀ᶠ N in atTop, G i N) ∧ Facts (rows X G N₀) := by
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
    coupling := h.coupling.imp fun C hC i N => hC _ _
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
    simp only [rows, readRow, hn]
    exact ht
  · obtain ⟨c, hc, D, H⟩ := slope h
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
    exact hi δ hδ _ (fun _ _ l => Nat.add_lt_add_right (hc l) _) H r e (original_at good hc a)

/-- **Closed: `SelectionFloor` holds.** -/
theorem selectionFloor : SelectionFloor := by
  intro X h
  obtain ⟨G, N₀, good, g⟩ := facts h
  obtain ⟨c, q, hc, hq, H, r, e, all⟩ := selection_of_facts g
  refine ⟨fun j => c j + N₀, fun n => q n * X.k, fun _ _ l => Nat.add_lt_add_right (hc l) _, fun _ _ l => Nat.mul_lt_mul_of_pos_right (hq l) (kpos h),
    fun n => H (q n), fun n => r (q n), fun n => e (q n), ?_⟩
  exact all.mono fun δ hδ => ⟨hδ.1, fun n => ⟨original_at good hc (hδ.2.1 _).1, (hδ.2.1 _).2⟩, hδ.2.2.1, hδ.2.2.2⟩

end
end TargetReconstruction.Energy.Floor
