import Recon.Stmt.Scalar
import Mathlib.Analysis.Complex.Hadamard

/-!
# `OnePoint` from `ScalarShift`

[OA `overlap_division_periods_dec24.md` §3, with the shift of `K` steps of OA `overlap_vacuum_energy_zero_dec26.md` (15) and the exponent 1/2 of the three lines]
-/

noncomputable section
open Set Filter Complex LatticeGap LatticeDag.Energy XuGap.ActualFiniteSU2OverlapU01
open scoped Topology

namespace Recon.OnePt

theorem exists_cosh {c : ℝ} (h1 : 1 ≤ c) (h2 : c ≤ 2) : ∃ u : ℝ, 0 ≤ u ∧ Real.cosh u = c := by
  have e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have e2 : (2 : ℝ) ≤ Real.cosh 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_add 1 1
      rw [one_add_one_eq_two] at this
      rw [this]; nlinarith
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-2 : ℝ)]
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) Real.continuous_cosh.continuousOn
    (show c ∈ Icc (Real.cosh 0) (Real.cosh 2) from ⟨by simpa using h1, h2.trans e2⟩)
  exact ⟨u, hu.1, e⟩

theorem norm_cosh_le (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div, Complex.norm_ofNat]
  gcongr
  refine (norm_add_le _ _).trans ?_
  simp [Complex.norm_exp]

/-- Three lines on the image of a strip under `cosh`: a bound on a real interval gives the geometric mean of the two bounds on the interval of twice the length. -/
theorem three_lines {D : ℂ → ℂ} {R m r b B : ℝ} (hD : DifferentiableOn ℂ D (Metric.ball 0 R)) (hr : 0 < r) (hm : 0 ≤ m) (hmr : m + r ≤ R / 8) (hr' : r ≤ R / 16)
    (hb : 0 ≤ b) (hbB : b ≤ B) (bound : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖D z‖ ≤ B) (small : ∀ y : ℝ, |y - m| ≤ r → ‖D y‖ ≤ b)
    {x : ℝ} (hx : |x - m| ≤ 2 * r) : ‖D x‖ ≤ b ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
  have mean : b ≤ b ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
    calc b = b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hb]
      _ ≤ _ := by gcongr
  by_cases h1 : |x - m| ≤ r
  · exact (small x h1).trans mean
  push_neg at h1
  -- the sign of `x - m`
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, |σ| = 1 ∧ x - m = σ * |x - m| := by
    rcases le_total 0 (x - m) with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨u, hu0, hu⟩ := exists_cosh (c := |x - m| / r) ((one_le_div hr).2 h1.le) ((div_le_iff₀ hr).2 hx)
  have cosh2 : Real.cosh (2 * u) ≤ 7 := by
    rw [Real.cosh_two_mul, Real.sinh_sq, hu]
    have : |x - m| / r ≤ 2 := (div_le_iff₀ hr).2 hx
    have : 0 ≤ |x - m| / r := by positivity
    nlinarith
  let g : ℂ → ℂ := fun ζ => (m : ℂ) + (σ * r : ℝ) * Complex.cosh (((2 * u : ℝ) : ℂ) * ζ)
  have g_mem : ∀ ζ ∈ HadamardThreeLines.verticalClosedStrip 0 1, g ζ ∈ Metric.ball (0 : ℂ) R := by
    intro ζ hζ
    have hζ' : ζ.re ∈ Icc (0 : ℝ) 1 := hζ
    rw [mem_ball_zero_iff]
    have c1 : ‖Complex.cosh (((2 * u : ℝ) : ℂ) * ζ)‖ ≤ 7 := by
      refine (norm_cosh_le _).trans (le_trans ?_ cosh2)
      rw [Complex.re_ofReal_mul]
      refine Real.cosh_le_cosh.2 ?_
      rw [abs_of_nonneg (by have := hζ'.1; positivity), abs_of_nonneg (by positivity)]
      nlinarith [hζ'.2]
    calc ‖g ζ‖ ≤ ‖(m : ℂ)‖ + ‖((σ * r : ℝ) : ℂ)‖ * ‖Complex.cosh (((2 * u : ℝ) : ℂ) * ζ)‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ m + r * 7 := by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_nonneg hm, abs_of_pos hr]
        gcongr
      _ < R := by linarith
  have g_diff : Differentiable ℂ g := by fun_prop
  have closed : closure (HadamardThreeLines.verticalStrip 0 1) = HadamardThreeLines.verticalClosedStrip 0 1 := by
    rw [HadamardThreeLines.verticalStrip, HadamardThreeLines.verticalClosedStrip, ← closure_Ioo zero_ne_one, ← Complex.closure_preimage_re]
  have cd : DiffContOnCl ℂ (D ∘ g) (HadamardThreeLines.verticalStrip 0 1) := by
    have : DifferentiableOn ℂ (D ∘ g) (HadamardThreeLines.verticalClosedStrip 0 1) := hD.comp g_diff.differentiableOn g_mem
    exact DifferentiableOn.diffContOnCl (by rwa [closed])
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' (D ∘ g) (z := (1 / 2 : ℂ)) (a := b) (b := B)
    (by constructor <;> norm_num) cd
    ⟨B, by rintro _ ⟨ζ, hζ, rfl⟩; exact bound _ (g_mem ζ hζ)⟩ ?_ (fun ζ hζ => bound _ (g_mem ζ (by
      have : ζ.re = 1 := hζ
      constructor <;> simp [this])))
  · have half : g (1 / 2 : ℂ) = (x : ℂ) := by
      simp only [g]
      rw [show ((2 * u : ℝ) : ℂ) * (1 / 2) = (u : ℂ) by push_cast; ring, ← Complex.ofReal_cosh, hu, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      rw [mul_assoc, mul_div_cancel₀ _ hr.ne', ← hσx]; ring
    simp only [Function.comp_apply, half] at key
    norm_num at key ⊢
    exact key
  · intro ζ hζ
    have e0 : ζ.re = 0 := hζ
    have e1 : ζ = (ζ.im : ℂ) * I := by apply Complex.ext <;> simp [e0]
    have e2 : g ζ = ((m + σ * r * Real.cos (2 * u * ζ.im) : ℝ) : ℂ) := by
      simp only [g]
      rw [e1, show ((2 * u : ℝ) : ℂ) * ((ζ.im : ℂ) * I) = ((2 * u * ζ.im : ℝ) : ℂ) * I by push_cast; ring, Complex.cosh_mul_I]
      push_cast; simp
    simp only [Function.comp_apply, e2]
    refine small _ ?_
    rw [add_sub_cancel_left, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)

theorem exists_pos_le {f : ℕ → ℝ} (pos : ∀ n, 0 < f n) (n₀ : ℕ) : ∃ c > 0, ∀ n < n₀, c ≤ f n := by
  induction n₀ with
  | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ k ih =>
    obtain ⟨c, hc, H⟩ := ih
    refine ⟨min c (f k), lt_min hc (pos k), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | h
    · exact (min_le_left _ _).trans (H n h)
    · exact h ▸ min_le_right _ _

variable {fam : CouplingFamily} {S : Disk fam} {l K : ℕ} {C₁ : ℝ}

theorem norm_F {δ : ℝ} (h : δ ∈ fam.I) (i N : ℕ) : ‖S.F i N δ‖ = Real.exp (-S.w δ i N) * ZA fam δ i N := by
  rw [S.F_eq i N δ h, Complex.norm_real, Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (ZA_eq fam δ i N).1).le]

/-- The first boxes, at one coupling, for all cutoffs. -/
theorem first_boxes (twist : TwistBound S) {k : ℕ} (small : SmallBoxes S k) {m : ℝ} (hm : m ∈ fam.I) :
    ∃ c > 0, ∀ i < k, ∀ N, c ≤ ‖S.F i N m‖ := by
  obtain ⟨A, hA⟩ := small
  have one : ∀ i, ∃ c > 0, i < k → ∀ N, c ≤ ‖S.F i N m‖ := by
    intro i
    by_cases hi : i < k
    · obtain ⟨N₀, h0⟩ := eventually_atTop.1 (twist i m hm (Real.exp (-A) / 2) (by positivity))
      obtain ⟨c, hc, H⟩ := exists_pos_le (f := fun N => ‖S.F i N m‖) (fun N => by simp only [norm_F hm]; exact mul_pos (Real.exp_pos _) (ZA_eq fam m i N).1) N₀
      refine ⟨min c (Real.exp (-A) / 2), lt_min hc (by positivity), fun _ N => ?_⟩
      rcases lt_or_le N N₀ with h | h
      · exact (min_le_left _ _).trans (H N h)
      · refine (min_le_right _ _).trans ?_
        rw [norm_F hm]
        linarith [h0 N h, hA i hi N m hm]
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  choose c hc H using one
  obtain ⟨d, hd, H'⟩ := exists_pos_le hc k
  exact ⟨d, hd, fun i hi N => (H' i hi).trans (H i hi N)⟩

/-- Every coupling `δ'` of the box `(i, N + K)` in the shorter interval is reached from a coupling `δ` of the box `(i + lK, N)`. -/
theorem reach (shift : CouplingShift fam l K C₁) (h0 : 0 < C₁) (i N : ℕ) {δ' : ℝ} (h : δ' ∈ Icc (fam.lo + C₁) (fam.hi - C₁)) :
    ∃ δ ∈ Icc δ' (δ' + C₁), (fam.tr δ).β (i + l * K) N = (fam.tr δ').β i (N + K) := by
  obtain ⟨c, hc, C, rate⟩ := fam.rate
  have sub : Icc δ' (δ' + C₁) ⊆ fam.I := fun y hy => ⟨by linarith [h.1, hy.1], by linarith [h.2, hy.2]⟩
  have mono : ∀ i N, ∀ x ∈ fam.I, ∀ y ∈ fam.I, x ≤ y → (fam.tr x).β i N ≤ (fam.tr y).β i N := fun i N x hx y hy hxy => by
    have := (rate i N x hx y hy hxy).1
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 hxy)]
  have cont : ContinuousOn (fun δ => (fam.tr δ).β (i + l * K) N) (Icc δ' (δ' + C₁)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal |C|) fun x hx y hy => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _)]
    rcases le_total x y with hxy | hxy
    · have h1 := (rate (i + l * K) N x (sub hx) y (sub hy) hxy).2
      have h2 := mono (i + l * K) N x (sub hx) y (sub hy) hxy
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sub_nonneg.2 hxy))
    · have h1 := (rate (i + l * K) N y (sub hy) x (sub hx) hxy).2
      have h2 := mono (i + l * K) N y (sub hy) x (sub hx) hxy
      rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sub_nonneg.2 hxy))
  have hδ' : δ' ∈ fam.I := sub ⟨le_rfl, by linarith⟩
  obtain ⟨a, ha, ea⟩ := shift i N δ' ⟨h.1, by linarith [h.2]⟩
  obtain ⟨b, hb, eb⟩ := shift i N (δ' + C₁) ⟨by linarith [h.1], by linarith [h.2]⟩
  have low : (fam.tr δ').β (i + l * K) N ≤ (fam.tr δ').β i (N + K) := ea ▸ mono _ _ a ⟨by linarith [ha.1, h.1], ha.2.trans hδ'.2⟩ δ' hδ' ha.2
  have high : (fam.tr δ').β i (N + K) ≤ (fam.tr (δ' + C₁)).β (i + l * K) N :=
    eb ▸ mono _ _ δ' hδ' b ⟨by linarith [hb.1, h.1], by linarith [hb.2, h.2]⟩ (by linarith [hb.1])
  obtain ⟨δ, hδ, e⟩ := intermediate_value_Icc (by linarith : δ' ≤ δ' + C₁) cont ⟨low, high⟩
  exact ⟨δ, hδ, e⟩

theorem denominator_congr {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (β : ℝ) : denominator (n := n) β 0 = denominator (n := m) β 0 := by
  subst h; rfl

/-- The same lattice at the same bare coupling has the same partition function. -/
theorem same_ZA {j : ℕ} (h : Lattices fam j l) (hK : 0 < K) (shift : CouplingShift fam l K C₁) {δ δ' : ℝ} (i N : ℕ)
    (e : (fam.tr δ).β (i + l * K) N = (fam.tr δ').β i (N + K)) : ZA fam δ (i + l * K) N = ZA fam δ' i (N + K) := by
  have size : (fam.tr δ).size (i + l * K) N = (fam.tr δ').size i (N + K) :=
    (size_common fam δ fam.lo _ _).trans (((h.twoBoxes hK shift).size i N).trans (size_common fam fam.lo δ' _ _))
  rw [(ZA_eq fam δ _ _).2, (ZA_eq fam δ' _ _).2, e, denominator_congr size]

/-- **`OnePoint`** from the comparison of the scalars. The interval of the couplings must have at least the length `4 C₁`: the induction loses `C₁` at each end, and the
inequality of three lines gives it back. In the notes `lo = 0`, `hi = R/8` and `C₁ < R/100`. -/
theorem onePoint {j : ℕ} (h : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi) (size : PartitionSize S) (twist : TwistBound S)
    (small : SmallBoxes S (l * K)) (shift : CouplingShift fam l K C₁) (scalar : ScalarShift S l K C₁) : OnePoint S := by
  obtain ⟨M₀, hM₀⟩ := size
  obtain ⟨η₀, hη₀⟩ := scalar
  have hlK : 0 < l * K := Nat.mul_pos h.pos hK
  have R0 := S.pos
  have lo0 := S.lo
  have hiR := S.hi
  obtain ⟨m, hm⟩ : ∃ m, m = (fam.lo + fam.hi) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (fam.hi - fam.lo) / 2 - C₁ := ⟨_, rfl⟩
  have hmI : m ∈ fam.I := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, first⟩ := first_boxes twist small hmI
  set M := max M₀ 0
  set η := max η₀ 0
  set A := max (-Real.log c) (4 * (M + η) + 1) with hA
  have M0 : 0 ≤ M := le_max_right _ _
  have η0 : 0 ≤ η := le_max_right _ _
  have A1 : 4 * (M + η) + 1 ≤ A := le_max_right _ _
  have V : ∀ i, S.L i ^ 4 = ((3 : ℝ) ^ i) ^ 4 := fun i => by rw [Disk.L, h.side]
  have V1 : ∀ i, 1 ≤ S.L i ^ 4 := fun i => by rw [V]; exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have VQ : ∀ i, 81 * S.L i ^ 4 ≤ S.L (i + l * K) ^ 4 := fun i => by
    rw [V, V, pow_add, mul_pow, mul_comm]
    have : (3 : ℝ) ^ 1 ≤ 3 ^ (l * K) := pow_le_pow_right₀ (by norm_num) hlK
    have : ((3 : ℝ) ^ 1) ^ 4 ≤ (3 ^ (l * K)) ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
    have p : (0 : ℝ) ≤ (3 ^ i) ^ 4 := by positivity
    nlinarith
  suffices H : ∀ i N, ∃ y : ℝ, |y - m| ≤ r ∧ Real.exp (-(A * S.L i ^ 4)) ≤ ‖S.F i N y‖ by
    refine ⟨A, fun i N => ?_⟩
    obtain ⟨y, hy, e⟩ := H i N
    obtain ⟨b1, b2⟩ := abs_le.1 hy
    exact ⟨y, abs_le.2 ⟨by linarith, by linarith⟩, e⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro N
  rcases lt_or_le i (l * K) with hi | hi
  · refine ⟨m, by rw [sub_self, abs_zero]; linarith, le_trans ?_ (first i hi N)⟩
    rw [← Real.le_log_iff_exp_le hc]
    have := V1 i
    have : -Real.log c ≤ A := le_max_left _ _
    nlinarith
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨δ', hδ', e'⟩ := ih i' (by omega) (N + K)
    obtain ⟨b1, b2⟩ := abs_le.1 hδ'
    obtain ⟨δ, hδ, eβ⟩ := reach shift h0 i' N (δ' := δ') ⟨by linarith, by linarith⟩
    have hδI : δ ∈ fam.I := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hδ'I : δ' ∈ fam.I := ⟨by linarith, by linarith⟩
    -- the lower bound at `δ`
    have low : Real.exp (-(η * S.L (i' + l * K) ^ 4 + A * S.L i' ^ 4)) ≤ ‖S.F (i' + l * K) N δ‖ := by
      have s := hη₀ i' N δ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ δ' ⟨by linarith [hδ.2], hδ.1⟩ eβ
      have s' : S.w δ (i' + l * K) N ≤ S.w δ' i' (N + K) + η * S.L (i' + l * K) ^ 4 :=
        s.trans (by gcongr; exact le_max_left _ _)
      rw [norm_F hδ'I] at e'
      rw [norm_F hδI, same_ZA h hK shift i' N eβ]
      calc _ = Real.exp (-(η * S.L (i' + l * K) ^ 4)) * Real.exp (-(A * S.L i' ^ 4)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(η * S.L (i' + l * K) ^ 4)) * (Real.exp (-S.w δ' i' (N + K)) * ZA fam δ' i' (N + K)) := by gcongr
        _ = Real.exp (-(S.w δ' i' (N + K) + η * S.L (i' + l * K) ^ 4)) * ZA fam δ' i' (N + K) := by rw [← mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (ZA_eq fam δ' _ _).1.le
    by_contra hcon
    have con : ∀ y : ℝ, |y - m| ≤ r → ‖S.F (i' + l * K) N y‖ < Real.exp (-(A * S.L (i' + l * K) ^ 4)) := fun y hy =>
      not_le.1 fun h => hcon ⟨y, hy, h⟩
    have W1 := V1 (i' + l * K)
    have W2 := VQ i'
    set W := S.L (i' + l * K) ^ 4
    have up := three_lines (D := S.F (i' + l * K) N) (R := S.R) (m := m) (r := r) (b := Real.exp (-(A * W))) (B := Real.exp (M * W)) (hM₀ _ N).1
      (by linarith) (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith))
      (fun z hz => ((hM₀ _ N).2.2 z hz).1.trans (Real.exp_le_exp.2 (by gcongr; exact le_max_left _ _)))
      (fun y hy => (con y hy).le) (x := δ) (abs_le.2 ⟨by linarith [hδ.1], by linarith [hδ.2]⟩)
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at up
    have := Real.exp_le_exp.1 (low.trans up)
    nlinarith

end Recon.OnePt

