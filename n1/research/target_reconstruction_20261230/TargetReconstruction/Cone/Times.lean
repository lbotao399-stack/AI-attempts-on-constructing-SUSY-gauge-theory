import TargetReconstruction.Cone.Nodes

/-!
# Odd functions and positive heat kernels

The geometric sum of the first k powers of the half difference in steps of 2t
inverts averaging at two adjacent points up to a kth difference. Applying this
both forwards and backwards gives the cancellation at the centre for odd data.
-/

namespace TargetReconstruction.Cone
open Filter
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Times

def D (t : ℝ) (f : ℝ → ℂ) (x : ℝ) := (f x - f (x + 2*t)) / 2

def L (t : ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, _ => 0
  | k+1, f => f + D t (L t k f)

variable (t u : ℝ) (k : ℕ) (f g : ℝ → ℂ)

lemma D_add : D t (f + g) = D t f + D t g := by
  ext1 x
  simp only [D, Pi.add_apply]
  ring

lemma D_comm : D t (D u f) = D u (D t f) := by
  ext1 x
  simp only [D, add_right_comm x (2*t) (2*u)]
  ring

lemma L_add : L t k (f + g) = L t k f + L t k g := by
  induction k with
  | zero => simp [L]
  | succ k ih => rw [L, ih, D_add, L, L]; abel

lemma L_D : L t k (D u f) = D u (L t k f) := by
  induction k with
  | zero => ext1 x; simp [L, D]
  | succ k ih => rw [L, ih, D_comm, L, D_add]

lemma L_comm : L t k (L u k f) = L u k (L t k f) := by
  suffices ∀ n, L t k (L u n f) = L u n (L t k f) from this k
  intro n
  induction n with
  | zero => rw [L, L]; simpa using (L_add t k 0 0).symm
  | succ n ih => rw [L, L_add, L_D, ih, L]

lemma telescope : L t k f - D t (L t k f) = f - (D t)^[k] f := by
  induction k generalizing f with
  | zero => ext1 x; simp [L, D]
  | succ k ih =>
    rw [L, D_add, ← L_D, Function.iterate_succ_apply]
    calc
      _ = f - D t f + (L t k (D t f) - D t (L t k (D t f))) := by abel
      _ = _ := by rw [ih]; abel

lemma centre (x : ℝ) :
    (L t k f x + L t k f (x+2*t))/2 = f x - (D t)^[k] f x := by
  change _ = (f - (D t)^[k] f) x
  rw [← telescope, Pi.sub_apply, D]
  ring

lemma odd_symm (ho : ∀ s, f (-s) = -f s) : ∀ x, L (-t) k f (-x) = -L t k f x := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    intro x
    simp only [L, Pi.add_apply, D, show -x + 2*(-t) = -(x+2*t) by ring, ih, ho]
    ring

lemma odd_identity (ho : ∀ s, f (-s) = -f s) :
    2 * L t k f t = L t k ((D (-t))^[k] f) t - L (-t) k ((D t)^[k] f) (-t) := by
  have h := centre t k (L (-t) k f) (-t)
  rw [show -t + 2*t = t by ring, L_comm, odd_symm t k f ho, (show
      (D t)^[k] (L (-t) k f) = L (-t) k ((D t)^[k] f) from
      (Function.Commute.iterate_right (L_D (-t) t k) k f).symm)] at h
  have h' := centre (-t) k (L t k f) t
  rw [show t + 2*(-t) = -t by ring, (show
      (D (-t))^[k] (L t k f) = L t k ((D (-t))^[k] f) from
      (Function.Commute.iterate_right (L_D t (-t) k) k f).symm)] at h'
  linear_combination h - h'

lemma norm_L {M : ℝ} (_hM : 0 ≤ M) (x : ℝ)
    (h : ∀ i : ℕ, i ≤ k → ‖f (x + 2*i*t)‖ ≤ M) : ‖L t k f x‖ ≤ k * M := by
  induction k generalizing x with
  | zero => simp [L]
  | succ k ih =>
    have a := ih x (fun i hi => h i (by omega))
    have b := ih (x+2*t) (by
      intro i hi
      convert h (i+1) (by omega) using 3
      push_cast
      ring)
    have c : ‖f x‖ ≤ M := by simpa using h 0 (by omega)
    rw [L, Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    rw [D, norm_div, Complex.norm_ofNat, Nat.cast_succ]
    linarith [norm_sub_le (L t k f x) (L t k f (x+2*t))]

lemma norm_D {M r : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ s, |s| ≤ r → ‖iteratedDeriv k f s‖ ≤ M) (x : ℝ)
    (hx : |x| + 2*k*|t| ≤ r) : ‖(D t)^[k] f x‖ ≤ M * |t|^k := by
  induction k generalizing f M r with
  | zero => simpa using h x (by simpa using hx)
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ', ← mul_assoc]
    push_cast at hx
    have hg : ContDiff ℝ ∞ (fun s => f (s + 2*t)) := hf.comp (by fun_prop)
    refine ih (D t f) (r := r - 2*|t|) (by unfold D; fun_prop) ?_ (by linarith)
    intro s hs
    have a : |s| ≤ r := by linarith [abs_nonneg t]
    have b : |s + 2*t| ≤ r := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    rw [iteratedDeriv_succ] at h
    have m := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)) y)
      (fun y hy => h y (abs_le.mpr hy)) (convex_Icc (-r) r) (abs_le.mp b) (abs_le.mp a)
    rw [show s - (s + 2*t) = -(2*t) by ring, norm_neg, norm_mul, Real.norm_eq_abs t, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)] at m
    unfold D
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_sub
      (hf.of_le (m := (k : ℕ∞ω)) (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)).le |>.contDiffAt)
      (hg.of_le (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)).le |>.contDiffAt), iteratedDeriv_comp_add_const, norm_div, Complex.norm_ofNat]
    linarith

lemma odd_bound {M : ℝ} (hM : 0 ≤ M) (hf : ContDiff ℝ ∞ f) (ho : ∀ s, f (-s) = -f s)
    (h : ∀ s, |s| ≤ 1 → ‖iteratedDeriv k f s‖ ≤ M)
    (ht : (1 + 4*k)*|t| ≤ 1) : ‖L t k f t‖ ≤ k * (M * |t|^k) := by
  have aux (u : ℝ) (hu : |u| = |t|) :
      ‖L u k ((D (-u))^[k] f) u‖ ≤ k * (M * |t|^k) := by
    apply norm_L _ _ _ (by positivity)
    intro i hi
    have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
    have a : |u + 2*i*u| + 2*k*|-u| ≤ 1 := by
      rw [abs_neg, hu]
      refine (add_le_add_left (abs_add_le _ _) _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(i:ℝ)), hu]
      nlinarith [mul_le_mul_of_nonneg_right hi' (abs_nonneg t)]
    simpa only [abs_neg, hu] using norm_D (-u) k f hf h _ a
  have b := aux (-t) (abs_neg _)
  rw [neg_neg] at b
  have a := (norm_sub_le _ _).trans (add_le_add (aux t rfl) b)
  rw [← odd_identity t k f ho, norm_mul, Complex.norm_ofNat] at a
  linarith

lemma L_succ : L t (k+1) f = L t k f + (D t)^[k] f := by
  rw [L]
  have h := telescope t k f
  conv_lhs => lhs; rw [sub_eq_iff_eq_add.mp h.symm]
  abel

lemma heat_diff {B : ℝ → ℂ} (ht : 0 < t) (h : HeatLike B t) :
    ∃ r : ℝ, 0 ≤ r ∧ (D t)^[k] B t = r := by
  obtain ⟨H, i1, i2, i3, X, F, h0, ha, hs, hB⟩ := h
  let Y : H →L[ℂ] H := (2:ℂ)⁻¹ • (1 - X (2*t))
  have hy (v : H) : Y v = (2:ℂ)⁻¹ • (v - X (2*t) v) := rfl
  have hx := hs (2*t) (by positivity)
  have symm (v w : H) : ⟪Y v, w⟫_ℂ = ⟪v, Y w⟫_ℂ := by
    simp [hy, hx.2]
    exact mul_comm _ _
  have pos (n : ℕ) (v : H) : ∃ r : ℝ, 0 ≤ r ∧ ⟪v, Y^[n] v⟫_ℂ = r := by
    induction n using Nat.twoStepInduction generalizing v with
    | zero =>
      exact ⟨‖v‖^2, by positivity, by simp [inner_self_eq_norm_sq_to_K]⟩
    | one =>
      have hn := (X t).le_of_opNorm_le (hs t ht.le).1 v
      rw [one_mul] at hn
      refine ⟨(‖v‖^2 - ‖X t v‖^2)/2, by nlinarith [norm_nonneg (X t v)], ?_⟩
      simp only [Function.iterate_one, hy, inner_smul_right, inner_sub_right]
      rw [two_mul, ha _ ht.le _ ht.le, mul_apply_eq_comp, ← (hs t ht.le).2]
      simp [inner_self_eq_norm_sq_to_K, div_eq_inv_mul]
    | more n ih _ =>
      rw [Function.iterate_succ_apply', ← symm, Function.iterate_succ_apply]
      exact ih (Y v)
  have e (n : ℕ) (s : ℝ) (h : t ≤ s) :
      (D t)^[n] B s = ∑ j, ⟪F j, X (s-t) (Y^[n] (F j))⟫_ℂ := by
    induction n generalizing s with
    | zero => exact hB s h
    | succ n ih =>
      rw [Function.iterate_succ_apply', D, ih _ h, ih _ (by linarith),
        show s + 2*t - t = s-t + 2*t by ring, ha _ (by linarith) _ (by positivity),
        ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Function.iterate_succ_apply', hy, map_smul, map_sub, inner_smul_right,
        inner_sub_right, mul_apply_eq_comp, div_eq_inv_mul]
  choose r hr he using pos k
  refine ⟨∑ j, r (F j), Finset.sum_nonneg (fun i _ => hr _), ?_⟩
  simp [e k t le_rfl, h0, he]

lemma heat_bound {B : ℝ → ℂ} (ht : 0 < t) (h : HeatLike B t) :
    ∃ r : ℝ, ‖B t‖ ≤ r ∧ L t (k+1) B t = r := by
  induction k with
  | zero =>
    obtain ⟨r, hr, he⟩ := heat_diff t 0 ht h
    change B t = _ at he
    exact ⟨r, by rw [he, Complex.norm_of_nonneg hr], by simp [L, D, he]⟩
  | succ k ih =>
    obtain ⟨r, hr, he⟩ := ih
    obtain ⟨s, hs, hf⟩ := heat_diff t (k+1) ht h
    exact ⟨r+s, by linarith, by rw [L_succ, Pi.add_apply, he, hf, Complex.ofReal_add]⟩

lemma L_const (z : ℂ) : L t (k+1) (fun _ => z) = fun _ => z := by
  induction k with
  | zero => ext1 x; simp [L, D]
  | succ k ih => rw [L, ih]; ext1 x; simp [D]

/-- A real upper bound for the heat value which approximates the constant term. -/
lemma estimate {B : ℕ → ℝ → ℝ → ℂ} {e : ℕ → ℂ} {a b : ℤ}
    (hB : ∀ R t, 1 ≤ R → 0 < t → HeatLike (B R t) t) (h : OddEstimate B e a b) :
    ∃ K : ℕ, ∀ k : ℕ, ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧
      ∀ R : ℕ, 1 ≤ R → ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ∃ r : ℝ, ‖B R t t‖ ≤ r ∧ ‖(r:ℂ) - e R‖ ≤ C * ((R:ℝ)^a / t^K + (R:ℝ)^b * t^k) := by
  obtain ⟨K, h⟩ := h
  refine ⟨K, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h (k+1)
  let d := ((k+1:ℕ):ℝ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d * |C|, 1 / (1 + 4*d), by positivity, by positivity, fun R hR t ht ht₀ => ?_⟩
  have hR' : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R from hR)
  have ht' := (le_div_iff₀ (by positivity : 0 < 1 + 4*d)).mp ht₀
  have ht1 : t ≤ 1 := by nlinarith
  obtain ⟨O, hf, ho, hder, herr⟩ := hC R hR t ht ht1
  let E := fun s => B R t s - e R - O s
  have hE : ‖L t (k+1) E t‖ ≤ d * (|C| * (R:ℝ)^a / t^K) := by
    apply norm_L _ _ _ (by positivity)
    intro i hi
    have hi' : (i:ℝ) ≤ d := Nat.cast_le.mpr hi
    refine (herr _ (by nlinarith [show 0 ≤ (i:ℝ) by positivity] : t ≤ t + 2*i*t)
      (by nlinarith)).trans ?_
    gcongr
    exact le_abs_self _
  have hO : ‖L t (k+1) O t‖ ≤ d * (|C| * (R:ℝ)^b * t^k) := by
    have a1 := odd_bound t (k+1) O (M := |C| * (R:ℝ)^b) (by positivity) hf ho
      (fun s hs => (hder s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
      (by rw [abs_of_pos ht, mul_comm]; exact ht')
    rw [abs_of_pos ht] at a1
    exact a1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht.le ht1 (Nat.le_succ k)) (by positivity)) hd.le)
  obtain ⟨r, hr, he⟩ := heat_bound t k ht (hB R t hR ht)
  refine ⟨r, hr, ?_⟩
  have eq : B R t = (E + O) + (fun _ => e R) := by ext1 s; simp [E]
  rw [← he, eq, L_add, L_const, Pi.add_apply, add_sub_cancel_right, L_add, Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add hE hO).trans (le_of_eq (by ring)))

end Times

/-- N7. Finite differences remove the odd part with any prescribed power of time. -/
theorem timesNode : TimesNode := by
  intro B a b hB h
  obtain ⟨K, hK⟩ := Times.estimate hB h
  refine ⟨K, fun k => ?_⟩
  obtain ⟨C, t₀, _, ht₀, h⟩ := hK k
  refine ⟨C, t₀, ht₀, fun R hR t ht ht' => ?_⟩
  obtain ⟨r, hr, he⟩ := h R hR t ht ht'
  simp only [Pi.zero_apply, sub_zero, Complex.norm_of_nonneg ((norm_nonneg _).trans hr)] at he
  exact hr.trans he

/-- N8. Along the radii N^(K+1) at time 1/N, the error grows at most quadratically. -/
theorem signNode : SignNode := by
  intro B m c n hB hc hm h
  obtain ⟨K, hK⟩ := Times.estimate hB h
  obtain ⟨C, t₀, hC, ht₀, h⟩ := hK ((K+1)*4)
  obtain ⟨R₀, hm⟩ := eventually_atTop.mp hm
  let s := max |n.im| (-n.re)
  suffices s ≤ 0 by
    obtain ⟨a,b⟩ := max_le_iff.mp this
    exact ⟨abs_nonpos_iff.mp a, neg_nonpos.mp b⟩
  by_contra! hs
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (R₀:ℝ) 1) (max t₀⁻¹ (2*C/(c*s))))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at hN
  have hN1 : 1 < (N:ℝ) := hN.1.2
  have hN0 : 0 < (N:ℝ) := by linarith
  let R := N^(K+1)
  have hR : (R:ℝ) = (N:ℝ)^(K+1) := by simp [R]
  have hNR : (N:ℝ) ≤ R := by
    rw [hR]
    exact le_self_pow₀ hN1.le (by omega)
  have hR1 : 1 ≤ R := by exact_mod_cast (hN1.le.trans hNR)
  have hR0 : 0 < (R:ℝ) := hN0.trans_le hNR
  have hmR := hm R (by exact_mod_cast (hN.1.1.le.trans hNR))
  have hm0 : 0 ≤ m R := le_trans (by positivity) hmR
  obtain ⟨r, hr, he⟩ := h R hR1 (N:ℝ)⁻¹ (by positivity)
    ((inv_le_comm₀ hN0 ht₀).mpr hN.2.1.le)
  have a : (R:ℝ)^(1:ℤ) / ((N:ℝ)⁻¹)^K ≤ (R:ℝ)^2 := by
    rw [zpow_one, inv_pow, div_inv_eq_mul, sq]
    exact mul_le_mul_of_nonneg_left (by rw [hR]; exact pow_le_pow_right₀ hN1.le (by omega)) hR0.le
  have b : (R:ℝ)^(6:ℤ) * ((N:ℝ)⁻¹)^((K+1)*4) = (R:ℝ)^2 := by
    rw [inv_pow, pow_mul, ← hR, show (6:ℤ) = ↑(6:ℕ) by rfl, zpow_natCast]
    field_simp
  have lower : m R * s ≤ ‖(r:ℂ) - m R * n‖ := by
    unfold s
    rw [mul_max_of_nonneg _ _ hm0, max_le_iff]
    constructor
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp [abs_mul, abs_of_nonneg hm0]
    · refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im]
      linarith [norm_nonneg (B R (N:ℝ)⁻¹ (N:ℝ)⁻¹)]
  have up := (lower.trans he).trans (mul_le_mul_of_nonneg_left (add_le_add a b.le) hC)
  have big := (div_lt_iff₀ (by positivity : 0 < c*s)).mp (hN.2.2.trans_le hNR)
  linarith [mul_lt_mul_of_pos_right big (by positivity : 0 < (R:ℝ)^2),
    mul_le_mul_of_nonneg_right hmR hs.le]

end
end TargetReconstruction.Cone
