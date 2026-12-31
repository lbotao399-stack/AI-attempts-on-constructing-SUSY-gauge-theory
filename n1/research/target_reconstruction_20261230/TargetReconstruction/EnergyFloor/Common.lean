import TargetReconstruction.Statements.EnergyFloor
import Recon.Proof.Montel
import Recon.Proof.FamilyTools

/-!
# One coupling at which both partition functions are bounded below

`floor` bounds `e^{-u} Z_P` at one coupling. `simultaneous`: for late cutoffs there is one coupling at which both functions have half of this bound. The couplings converge along a subsequence, the functions converge locally uniformly
there, and `twist` is used at the limit of the couplings only.

`slope` is the only lemma of this route that uses the clause `coupling`. The selection `selection_of_facts` uses this clause too.

Port to Lean 4.32 of `n1/research/overlap_first_period_20261231/FirstPeriod/{Common,Prices}.lean` (#2545, Guo Shaoyang), without the strict positivity of `Z_P`.
-/

namespace TargetReconstruction.Energy.Floor
noncomputable section
open Set Filter Complex
open scoped Topology

variable {X : Model}

theorem inBall (h : X.GoodFloor) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : (x : ℂ) ∈ Metric.ball (0 : ℂ) X.R := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.lo.trans hx.1)]
  linarith [hx.2, h.hi, h.R]

theorem norm_F (h : X.GoodFloor) (i N : ℕ) {δ : ℝ} (hδ : δ ∈ Icc X.lo X.hi) : ‖X.F i N δ‖ = (X.F i N δ).re := by
  obtain ⟨e, p, -⟩ := h.real i N δ hδ
  rw [← Complex.abs_re_eq_norm.2 e, abs_of_pos p]

theorem norm_FP (h : X.GoodFloor) (i N : ℕ) {δ : ℝ} (hδ : δ ∈ Icc X.lo X.hi) : ‖X.FP i N δ‖ = (X.FP i N δ).re := by
  obtain ⟨-, -, e, p, -⟩ := h.real i N δ hδ
  rw [← Complex.abs_re_eq_norm.2 e, abs_of_nonneg p]

theorem kpos (h : X.GoodFloor) : 0 < X.k := by
  rcases Nat.eq_zero_or_pos X.k with e | e
  · have h1 := h.volume 0
    rw [e, Nat.add_zero] at h1
    linarith [h.one 0]
  · exact e

/-- **The bounds of the real slope of the bare coupling.** The upper bound comes from the bound of the derivative in `coupling`. -/
theorem slope (h : X.GoodFloor) : ∃ c > 0, ∃ D : ℝ, ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi,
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

/-- A lower bound for `Z_P` at couplings that depend on the cutoff gives, for late cutoffs, half of it for both functions at one coupling. -/
theorem simultaneous (h : X.GoodFloor) {i : ℕ} {b : ℝ} (pos : 0 < b) (low : ∀ᶠ N in atTop, ∃ y ∈ Icc X.lo X.hi, b ≤ (X.FP i N y).re) :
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

/-- The pair of the `i`-th retained period and the cutoff `N` is good for `A`: both functions are at least `e^{-A V}` at one coupling. -/
def Priced (X : Model) (A : ℝ) (i N : ℕ) : Prop :=
  ∃ y ∈ Icc X.lo X.hi, Real.exp (-(A * X.V (i * X.k))) ≤ (X.FP (i * X.k) N y).re ∧ Real.exp (-(A * X.V (i * X.k))) ≤ (X.F (i * X.k) N y).re

/-- One `A` for all retained periods; the first good cutoff depends on the period. -/
theorem priced (h : X.GoodFloor) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ᶠ N in atTop, Priced X A i N := by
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

end
end TargetReconstruction.Energy.Floor
