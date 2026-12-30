import XuGap.Sprint171Grid

/-! Fixed windows on one common sequence. Only the shell estimate
is applied on the moving roster. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real XuGap.Sprint110
namespace XuGap.Sprint171
variable {n : ℕ} {P : Record n} {H : ℕ → ℕ}

def terminalAt (P : Record n) (l : Stage) (x : Point n) : ℂ := (P x l).terminal univ

structure Charges (P : Record n) (H : ℕ → ℕ) where
  A : ℝ
  D : ℝ
  L : ℕ
  q : ℝ
  hA : 0 ≤ A
  hD : 0 ≤ D
  hq : 0 ≤ q
  hq' : q < 1
  grows : Tendsto H atTop atTop
  shells : ∀ᶠ l in ordered, Nonempty (ShellData (roster n (H l.1))
    (fun x => (P x l).w univ) A D q L)

def Charges.cost (b : Charges P H) : ℝ :=
  (b.L : ℝ)^15 * b.A * b.D * 20^20 * (1 - exp (-(1/2)))⁻¹ * (b.q^0 / (1-b.q))

theorem Charges.on_box (b : Charges P H) (R : ℕ) :
    ∀ᶠ l in ordered, R < H l.1 ∧ ∑ x ∈ box n R, ‖(P x l).w univ‖ ≤ b.cost := by
  have hfit : ∀ᶠ l in ordered, R < H l.1 := by
    change ∀ᶠ i in atTop, ∀ᶠ _j : ℕ in atTop, R < H i
    exact (b.grows.eventually (eventually_gt_atTop R)).mono fun _ hi => Eventually.of_forall fun _ => hi
  filter_upwards [hfit, b.shells] with l hl hl'
  obtain ⟨data⟩ := hl'
  exact ⟨hl, (sum_le_sum_of_subset_of_nonneg (fits n hl) fun _ _ _ =>
    norm_nonneg _).trans (data.total b.hA b.hD b.hq b.hq')⟩

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
  {v : Λ → ℂ} {ξ : ℂ}

/-- The error is absolute and summable *on a prescribed finite window*.
There is no convergence assumption for any individual extracted term. -/
theorem Selected.box_error (h : Selected P μ v) (b : Charges P H)
    (hn : n ≤ 5) (hsq : ∀ᵐ t ∂μ, v t ^ 2 = ξ)
    (R : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in ordered, R < H l.1 ∧
      ∑ x ∈ box n R, ‖terminalAt P l x - connected ξ n‖ < b.cost + ε := by
  let E := fun l x => ‖terminalAt P l x + (P x l).w univ - connected ξ n‖
  have hlim : Tendsto (fun l => ∑ x ∈ box n R, E l x) ordered (𝓝 0) := by
    have hx : ∀ x, Tendsto (fun l => E l x) ordered (𝓝 0) := by
      intro x
      simpa only [E, terminalAt, sub_self, norm_zero] using
        ((h.full_limit hn hsq x).sub (tendsto_const_nhds (x := connected ξ n))).norm
    simpa only [sum_const_zero] using
      tendsto_finset_sum (box n R) (fun x _ => hx x)
  filter_upwards [b.on_box R, hlim.eventually (gt_mem_nhds he)] with l hl hE
  have hsmall : ∑ x ∈ box n R, E l x < ε := hE
  refine ⟨hl.1, ?_⟩
  calc
    _ ≤ ∑ x ∈ box n R, (‖(P x l).w univ‖ + E l x) := by
      apply sum_le_sum
      intro x _
      have ht := norm_sub_le (terminalAt P l x + (P x l).w univ - connected ξ n) ((P x l).w univ)
      rw [sub_right_comm, add_sub_cancel_right, add_comm] at ht
      exact ht
    _ < _ := by rw [sum_add_distrib]; exact add_lt_add_of_le_of_lt hl.2 hsmall

/-- Complex phase, lower and upper costs and the full absolute budget
all refer to the same sample. No estimate on the full signed sum. -/
def Bounds (P : Record n) (H : ℕ → ℕ) (R : ℕ) (l : Stage)
    (p : ℂ) (main δ : ℝ) : Prop :=
  let T := terminalAt P l
  let X := box n R
  R < H l.1 ∧
  ‖(∑ x ∈ X, T x) - X.card • p‖ < δ ∧
  main - δ < ‖∑ x ∈ X, T x‖ ∧
  ‖∑ x ∈ X, T x‖ ≤ ∑ x ∈ X, ‖T x‖ ∧
  ∑ x ∈ X, ‖T x‖ < main + δ ∧
  ∑ x ∈ X, ‖T x‖ ≤ ∑ x ∈ roster n (H l.1), ‖T x‖

theorem Selected.fixed_window (h : Selected P μ v) (b : Charges P H)
    (hn : n ≤ 5) (hsq : ∀ᵐ t ∂μ, v t ^ 2 = ξ)
    (R : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      Bounds P H R (i,j) (connected ξ n)
        ((2*(R : ℝ)+1)^(3*n) * ‖connected ξ n‖) (b.cost + ε) := by
  suffices ∀ᶠ l in ordered, Bounds P H R l (connected ξ n)
      ((2*(R : ℝ)+1)^(3*n) * ‖connected ξ n‖) (b.cost + ε) from this
  filter_upwards [h.box_error b hn hsq R he] with l hl
  obtain ⟨hs, hlo, hmid, hhi⟩ := subwindow_estimate hl.2 (box n R) (Subset.refl _)
  rw [box_card] at hlo hhi
  push_cast at hlo hhi
  exact ⟨hl.1, hs, hlo, hmid, hhi,
    sum_le_sum_of_subset_of_nonneg (fits n hl.1) fun _ _ _ => norm_nonneg _⟩

theorem fourth {P : Record 3} (h : Selected P μ v) (b : Charges P H)
    (hsq : ∀ᵐ t ∂μ, v t ^ 2 = ξ) (R : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      Bounds P H R (i,j) (-2 * ξ^2)
        ((2*(R : ℝ)+1)^9 * (2 * ‖ξ‖^2)) (b.cost + ε) := by
  have hh := h.fixed_window b (by decide) hsq R he
  have hn : ‖connected ξ 3‖ = 2 * ‖ξ‖^2 := by norm_num [connected, norm_mul, norm_pow]
  rw [hn] at hh
  exact hh

theorem sixth {P : Record 5} (h : Selected P μ v) (b : Charges P H)
    (hsq : ∀ᵐ t ∂μ, v t ^ 2 = ξ) (R : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      Bounds P H R (i,j) (16 * ξ^3)
        ((2*(R : ℝ)+1)^15 * (16 * ‖ξ‖^3)) (b.cost + ε) := by
  have hh := h.fixed_window b (by decide) hsq R he
  have hn : ‖connected ξ 5‖ = 16 * ‖ξ‖^3 := by norm_num [connected, norm_mul, norm_pow]
  rw [hn] at hh
  exact hh

end XuGap.Sprint171

#print axioms XuGap.Sprint171.Charges.on_box
#print axioms XuGap.Sprint171.Selected.box_error
#print axioms XuGap.Sprint171.Selected.fixed_window
#print axioms XuGap.Sprint171.fourth
#print axioms XuGap.Sprint171.sixth
