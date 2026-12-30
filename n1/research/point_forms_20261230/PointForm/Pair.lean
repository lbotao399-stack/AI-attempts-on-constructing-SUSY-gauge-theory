import PointForm.Order

/-! # Two fields: decay in both frequencies

`pair` is `⟨w, φ_V(G₁) φ_W(G₂) v⟩` for two atoms with frequencies `k`, `l`. It decays

* in `⟨k + l, e⟩` for every `e`: both derivatives together move to generators on `v` and `w` (`pair_total`);
* in `⟨l, u⟩ > 0` for every direction `u` of positive energy, by one field alone (`pair_second`);
* in `⟨k, u⟩ > 0`, where the two fields commute up to a sign (`pair_first`).

`|⟨l, u⟩| ≤ ⟨l, u⟩₊ + ⟨k, u⟩₊ + |⟨k + l, u⟩|`, and the directions `u` span `E4`. So `pair` decays in `|k| + |l|` (`pair_rapid`). -/

noncomputable section

open scoped ContDiff SchwartzMap Topology InnerProductSpace ComplexConjugate Real
open Filter Complex GoT GoT.Theory LatticeGap SchwartzKernel

namespace PointForm

/-- Windows and frequencies of two atoms. -/
abbrev Two := (E4 × E4) × (E4 × E4)

/-- The weight of two atoms. -/
def ww (x : Two) : ℝ := wt x.1 * wt x.2

theorem ww_nonneg (x : Two) : 0 ≤ ww x := mul_nonneg (wt_pos _).le (wt_pos _).le

theorem wt_neg (a : E4 × E4) : wt (a.1, -a.2) = wt a := by simp [wt]

theorem cj_atom (g : Test) (a : E4 × E4) : Deriv.cj (atom g a) = atom (Deriv.cj g) (a.1, -a.2) := by
  ext x
  rw [Deriv.cj_apply, atom_apply, atom_apply, map_mul, Deriv.cj_apply]
  congr 1
  rw [wave, wave, ← exp_conj, map_mul, conj_ofReal, conj_I, inner_neg_right]
  congr 1; push_cast; ring

variable {T : Theory} {m : ℕ}

/-- The matrix element of two atoms. -/
def pair (V W : T.L) (w v : T.U.smooth) (g k : Test) (x : Two) : ℂ :=
  ⟪(w : T.H), (T.field V (atom g x.1) (T.field W (atom k x.2) v) : T.H)⟫_ℂ

theorem pair_le (h : Fields T) (V W : T.L) (w v : T.U.smooth) (g k : Test) (x : Two) :
    ‖pair V W w v g k x‖ ≤ ‖(T.field (T.star V) (atom (Deriv.cj g) (x.1.1, -x.1.2)) w : T.H)‖ * ‖(T.field W (atom k x.2) v : T.H)‖ := by
  rw [pair, h.field_star V (atom g x.1) (atom (Deriv.cj g) (x.1.1, -x.1.2)) (fun y => by rw [← cj_atom]; rfl)]
  exact norm_inner_le_norm _ _

section
variable {V W : T.L} (h : Fields T) (hV : Ord T m (T.star V)) (hW : Ord T m W)
include h hV hW

theorem pair_base (v w : T.U.smooth) (g k : Test) : ∃ C, 0 ≤ C ∧ ∀ x, ‖pair V W w v g k x‖ ≤ C * ww x ^ m := by
  obtain ⟨C, C0, hC⟩ := hV.on_atom w (Deriv.cj g)
  obtain ⟨D, D0, hD⟩ := hW.on_atom v k
  refine ⟨C * D, mul_nonneg C0 D0, fun x => (pair_le h V W w v g k x).trans ?_⟩
  have := hC (x.1.1, -x.1.2)
  rw [wt_neg] at this
  calc _ ≤ (C * wt x.1 ^ m) * (D * wt x.2 ^ m) := mul_le_mul this (hD _) (norm_nonneg _) ((norm_nonneg _).trans this)
    _ = _ := by rw [ww, mul_pow]; ring

omit hV hW in
theorem pair_step (v w : T.U.smooth) (g k : Test) (e : E4) (x : Two) :
    (2 * π * I * (⟪x.1.2 + x.2.2, e⟫_ℝ : ℝ) : ℂ) * pair V W w v g k x =
      pair V W w (T.U.gen e v) g k x + pair V W (T.U.gen e w) v g k x - pair V W w v (dir e g) k x - pair V W w v g (dir e k) x := by
  have s := Energy.gen_inner T.U e (T.field V (atom g x.1) (T.field W (atom k x.2) v)) w
  have e1 : T.U.gen e (T.field V (atom g x.1) (T.field W (atom k x.2) v)) =
      T.field V (atom g x.1) (T.field W (atom k x.2) (T.U.gen e v)) - T.field V (atom g x.1) (T.field W (atom (dir e k) x.2) v)
        - (2 * π * I * (⟪x.2.2, e⟫_ℝ : ℝ) : ℂ) • T.field V (atom g x.1) (T.field W (atom k x.2) v)
        - T.field V (atom (dir e g) x.1) (T.field W (atom k x.2) v)
        - (2 * π * I * (⟪x.1.2, e⟫_ℝ : ℝ) : ℂ) • T.field V (atom g x.1) (T.field W (atom k x.2) v) := by
    rw [gen_field_apply h, gen_field_apply h, dir_atom, dir_atom]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    abel
  rw [e1] at s
  simp only [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right] at s
  simp only [pair]
  rw [inner_add_left]
  push_cast
  linear_combination (-1 : ℂ) * s

theorem pair_total (e : E4) (n : ℕ) : ∀ (v w : T.U.smooth) (g k : Test),
    ∃ C, 0 ≤ C ∧ ∀ x : Two, |⟪x.1.2 + x.2.2, e⟫_ℝ| ^ n * ‖pair V W w v g k x‖ ≤ C * ww x ^ m := by
  induction n with
  | zero => intro v w g k; simpa using pair_base h hV hW v w g k
  | succ n ih =>
    intro v w g k
    obtain ⟨C1, p1, h1⟩ := ih (T.U.gen e v) w g k
    obtain ⟨C2, p2, h2⟩ := ih v (T.U.gen e w) g k
    obtain ⟨C3, p3, h3⟩ := ih v w (dir e g) k
    obtain ⟨C4, p4, h4⟩ := ih v w g (dir e k)
    refine ⟨C1 + C2 + C3 + C4, by positivity, fun x => ?_⟩
    have s := congrArg norm (pair_step (V := V) (W := W) h v w g k e x)
    set r := ⟪x.1.2 + x.2.2, e⟫_ℝ with hr
    have n1 : ‖(2 * π * I * (r : ℝ) : ℂ)‖ = 2 * π * |r| := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]; simp
    rw [norm_mul, n1] at s
    have big : |r| * ‖pair V W w v g k x‖ ≤ 2 * π * |r| * ‖pair V W w v g k x‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three, abs_nonneg r]) (norm_nonneg _)
    have tri := big.trans (s.trans_le ((norm_sub_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)))
    calc |r| ^ (n + 1) * ‖pair V W w v g k x‖ = |r| ^ n * (|r| * ‖pair V W w v g k x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left tri (by positivity)
      _ ≤ (C1 + C2 + C3 + C4) * ww x ^ m := by linarith [h1 x, h2 x, h3 x, h4 x]

theorem pair_second {u : E4} (hu : Up T.U u) (v w : T.U.smooth) (g k : Test) (S : Set Two) :
    Rapid S ww m (pair V W w v g k) fun x => max ⟪x.2.2, u⟫_ℝ 0 := fun n => by
  obtain ⟨C, C0, hC⟩ := hV.on_atom w (Deriv.cj g)
  obtain ⟨D, D0, hD⟩ := hW.decay h hu n v k
  refine ⟨C * D, mul_nonneg C0 D0, fun x _ => ?_⟩
  have := hC (x.1.1, -x.1.2)
  rw [wt_neg] at this
  rw [abs_of_nonneg (le_max_right _ _)]
  calc _ ≤ max ⟪x.2.2, u⟫_ℝ 0 ^ n * (_ * _) := mul_le_mul_of_nonneg_left (pair_le h V W w v g k x) (pow_nonneg (le_max_right _ _) n)
    _ = ‖(T.field (T.star V) (atom (Deriv.cj g) (x.1.1, -x.1.2)) w : T.H)‖ * (max ⟪x.2.2, u⟫_ℝ 0 ^ n * ‖(T.field W (atom k x.2) v : T.H)‖) := by ring
    _ ≤ (C * wt x.1 ^ m) * (D * wt x.2 ^ m) := mul_le_mul this (hD _) (by have := le_max_right ⟪x.2.2, u⟫_ℝ 0; positivity) ((norm_nonneg _).trans this)
    _ = _ := by rw [ww, mul_pow]; ring

end

/-- The two fields commute up to a sign, on the set `S`. -/
def Swap (V W : T.L) (g k : Test) (S : Set Two) : Prop :=
  ∃ ε : ℂ, ‖ε‖ ≤ 1 ∧ ∀ x ∈ S, T.field V (atom g x.1) * T.field W (atom k x.2) = ε • (T.field W (atom k x.2) * T.field V (atom g x.1))

theorem pair_first (h : Fields T) {V W : T.L} (hV : Ord T m V) (hW : Ord T m (T.star W)) {g k : Test} {S : Set Two} (sw : Swap V W g k S) {u : E4}
    (hu : Up T.U u) (v w : T.U.smooth) : Rapid S ww m (pair V W w v g k) fun x => max ⟪x.1.2, u⟫_ℝ 0 := fun n => by
  obtain ⟨ε, ε1, hε⟩ := sw
  obtain ⟨C, C0, hC⟩ := pair_second h hW hV hu v w k g Set.univ n
  refine ⟨C, C0, fun x hx => ?_⟩
  have e : pair V W w v g k x = ε * pair W V w v k g (x.2, x.1) := by
    have := LinearMap.congr_fun (hε x hx) v
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply] at this
    rw [pair, this, Submodule.coe_smul, inner_smul_right]; rfl
  have b := hC (x.2, x.1) trivial
  have s : ww (x.2, x.1) = ww x := mul_comm _ _
  rw [s] at b
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) b
  rw [e, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ε1

/-- **Decay in both frequencies.** -/
theorem pair_rapid (h : Fields T) (sp : T.U.SpectrumIn forwardCone) {V W : T.L} (hV : Ord T m V) (hV' : Ord T m (T.star V)) (hW : Ord T m W)
    (hW' : Ord T m (T.star W)) {g k : Test} {S : Set Two} (sw : Swap V W g k S) (v w : T.U.smooth) :
    Rapid S ww m (pair V W w v g k) fun x => 1 + ‖x.1.2‖ + ‖x.2.2‖ := by
  set M := pair V W w v g k
  have one : Rapid S ww m M fun _ => 1 := Rapid.one (by obtain ⟨C, C0, hC⟩ := pair_base h hV' hW v w g k; exact ⟨C, C0, fun x _ => hC x⟩)
  have total (e : E4) : Rapid S ww m M fun x => |⟪x.1.2 + x.2.2, e⟫_ℝ| := fun n => by
    obtain ⟨C, C0, hC⟩ := pair_total h hV' hW e n v w g k
    exact ⟨C, C0, fun x _ => by rw [abs_abs]; exact hC x⟩
  have key (u : E4) : Rapid S ww m M (fun x => ⟪x.1.2, u⟫_ℝ) ∧ Rapid S ww m M (fun x => ⟪x.2.2, u⟫_ℝ) := by
    have hu : u ∈ Submodule.span ℝ {u | Up T.U u} := by rw [up_span sp]; trivial
    induction hu using Submodule.span_induction with
    | mem u hu =>
      have a := ((pair_first h hV hW' sw hu v w).add (pair_second h hV' hW hu v w g k S)).add (total u)
      constructor <;> refine a.mono fun x _ => ?_
      all_goals
        rw [inner_add_left]
        generalize ⟪x.1.2, u⟫_ℝ = p
        generalize ⟪x.2.2, u⟫_ℝ = q
        have h1 := le_max_left p 0
        have h2 := le_max_right p 0
        have h3 := le_max_left q 0
        have h4 := le_max_right q 0
        have h5 := le_abs_self (p + q)
        have h6 := neg_abs_le (p + q)
        rw [abs_of_nonneg (by positivity : 0 ≤ max p 0 + max q 0 + |p + q|), abs_le]
        constructor <;> linarith
    | zero => simp only [inner_zero_right]; exact ⟨one.zero, one.zero⟩
    | add u u' _ _ a b => simp only [inner_add_right]; exact ⟨a.1.add b.1, a.2.add b.2⟩
    | smul c u _ a => simp only [inner_smul_right]; exact ⟨a.1.smul c, a.2.smul c⟩
  let b := stdOrthonormalBasis ℝ E4
  have abs' {θ : Two → ℝ} (r : Rapid S ww m M θ) : Rapid S ww m M fun x => |θ x| := r.mono fun x _ => by rw [abs_abs]
  have n1 : Rapid S ww m M fun x => ‖x.1.2‖ := (Rapid.sum Finset.univ one.zero fun i _ => abs' (key (b i)).1).mono fun x _ => by
    rw [abs_norm]; exact (norm_le_coord _).trans (le_abs_self _)
  have n2 : Rapid S ww m M fun x => ‖x.2.2‖ := (Rapid.sum Finset.univ one.zero fun i _ => abs' (key (b i)).2).mono fun x _ => by
    rw [abs_norm]; exact (norm_le_coord _).trans (le_abs_self _)
  exact (one.add n1).add n2

/-- For windows in a bounded region: an integrable bound of every order. -/
theorem Rapid.region {S : Set Two} {M : Two → ℂ} (r : Rapid S ww m M fun x => 1 + ‖x.1.2‖ + ‖x.2.2‖) {K : ℝ}
    (hK : ∀ x ∈ S, 1 + ‖x.1.1‖ ≤ K ∧ 1 + ‖x.2.1‖ ≤ K) (d : ℕ) : ∃ D, 0 ≤ D ∧ ∀ x ∈ S, ‖M x‖ ≤ D * (wt x.1 ^ d)⁻¹ * (wt x.2 ^ d)⁻¹ := by
  obtain ⟨C, C0, hC⟩ := r (2 * (m + d))
  refine ⟨C * |K| ^ (2 * (m + d)), by positivity, fun x hx => ?_⟩
  obtain ⟨k1, k2⟩ := hK x hx
  set A := 1 + ‖x.1.1‖
  set B := 1 + ‖x.2.1‖
  set P := (1 + ‖x.1.2‖) * (1 + ‖x.2.2‖) with hP
  have A0 : 0 < A := by positivity
  have B0 : 0 < B := by positivity
  have P0 : 0 < P := by positivity
  have K0 : 0 ≤ K := A0.le.trans k1
  have eW : ww x = A * B * P := by rw [ww, wt, wt]; ring
  have AB : A * B ≤ K ^ 2 := by rw [sq]; exact mul_le_mul k1 k2 B0.le K0
  have big : P ≤ (1 + ‖x.1.2‖ + ‖x.2.2‖) ^ 2 := by rw [hP]; nlinarith [norm_nonneg x.1.2, norm_nonneg x.2.2]
  have step : P ^ (m + d) * ‖M x‖ ≤ C * (A * B * P) ^ m := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (eW ▸ hC x hx)
    rw [abs_of_nonneg (by positivity), pow_mul]
    exact pow_le_pow_left₀ P0.le big _
  have step2 : P ^ d * ‖M x‖ ≤ C * (A * B) ^ m := by
    refine le_of_mul_le_mul_left ?_ (pow_pos P0 m)
    calc _ = P ^ (m + d) * ‖M x‖ := by ring
      _ ≤ _ := step
      _ = _ := by rw [mul_pow (A * B)]; ring
  have w1 : 0 < wt x.1 ^ d := pow_pos (wt_pos _) d
  have w2 : 0 < wt x.2 ^ d := pow_pos (wt_pos _) d
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (mul_pos w1 w2), abs_of_nonneg K0]
  calc ‖M x‖ * (wt x.1 ^ d * wt x.2 ^ d) = (A * B) ^ d * (P ^ d * ‖M x‖) := by rw [← mul_pow, ← ww, eW, mul_pow (A * B)]; ring
    _ ≤ (A * B) ^ d * (C * (A * B) ^ m) := mul_le_mul_of_nonneg_left step2 (by positivity)
    _ = C * (A * B) ^ (m + d) := by ring
    _ ≤ C * (K ^ 2) ^ (m + d) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) AB _) C0
    _ = _ := by rw [← pow_mul]

end PointForm
