import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # `LocalGroup`: translation of jets

A jet is a sequence `a : ℕ → H`, formally `a n = Kⁿ a₀`. `tau h a` is the jet of `e^{-ihK} a₀`, given by the power series. It converges for small `h`,
it keeps the scalar products of a symmetric family and so the radius of convergence. By repeated halving, `T k` is the translation by any time. -/

noncomputable section

open scoped InnerProductSpace Topology ComplexConjugate Nat
open Filter Complex Finset

namespace Recon.Jet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The coefficients of `e^{-ihK}`. -/
def co (h : ℝ) (n : ℕ) : ℂ := (-(I * h)) ^ n / n !

def tau (h : ℝ) (a : ℕ → H) : ℕ → H := fun n => ∑' m, co h m • a (n + m)

/-- The radius of convergence is at least `1/R`. -/
def An (R : ℝ) (a : ℕ → H) : Prop := ∀ r > R, ∃ C, ∀ n, ‖a n‖ ≤ C * n ! * r ^ n

/-- Formally `⟪K a, b⟫ = ⟪a, K b⟫`. -/
def Sym (a b : ℕ → H) : Prop := ∀ m n, ⟪a (m + 1), b n⟫_ℂ = ⟪a m, b (n + 1)⟫_ℂ

theorem norm_co (h : ℝ) (n : ℕ) : ‖co h n‖ = |h| ^ n / n ! := by simp [co]

theorem conj_co (h : ℝ) (n : ℕ) : conj (co h n) = co (-h) n := by simp [co]

theorem exp_sum {F : Type*} [Field F] [CharZero F] (x y : F) (N : ℕ) :
    ∑ p ∈ antidiagonal N, x ^ p.1 / p.1 ! * (y ^ p.2 / p.2 !) = (x + y) ^ N / N ! := by
  rw [(Commute.all x y).add_pow', sum_div]
  refine sum_congr rfl fun p hp => ?_
  have h := mem_antidiagonal.1 hp
  have e : (N.choose p.1 : F) = N ! / (p.1 ! * p.2 !) := by
    rw [← h, Nat.cast_add_choose F]
  have n0 : (N ! : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have n1 : (p.1 ! : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have n2 : (p.2 ! : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [nsmul_eq_mul, e]; field_simp; ring

theorem co_add (h k : ℝ) (N : ℕ) : ∑ p ∈ antidiagonal N, co h p.1 * co k p.2 = co (h + k) N := by
  simp only [co]; rw [exp_sum]; push_cast; ring_nf

omit [InnerProductSpace ℂ H] in
theorem An.shift {R : ℝ} (hR : 0 ≤ R) {a : ℕ → H} (ha : An R a) : An R fun n => a (n + 1) := by
  intro r hr
  obtain ⟨q, q1, q2⟩ := exists_between hr
  obtain ⟨C, hC⟩ := ha q q1
  have q0 : 0 < q := hR.trans_lt q1
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have key (n : ℕ) : (n + 1 : ℝ) * q ^ n * (r - q) ≤ r ^ (n + 1) := by
    induction n with
    | zero => simp; exact q0.le
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left ih q0.le
      have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q0.le q2.le (n + 1)) (sub_nonneg.2 q2.le)
      push_cast
      calc (n + 1 + 1 : ℝ) * q ^ (n + 1) * (r - q) = q * ((n + 1 : ℝ) * q ^ n * (r - q)) + q ^ (n + 1) * (r - q) := by ring
        _ ≤ q * r ^ (n + 1) + r ^ (n + 1) * (r - q) := add_le_add h1 h2
        _ = _ := by ring
  refine ⟨C * q * r / (r - q), fun n => (hC (n + 1)).trans ?_⟩
  have p : 0 < r - q := sub_pos.2 q2
  rw [Nat.factorial_succ]; push_cast
  have := mul_le_mul_of_nonneg_left (key n) (by positivity : 0 ≤ C * q * n !)
  rw [show C * q * r / (r - q) * n ! * r ^ n = C * q * n ! * r ^ (n + 1) / (r - q) by ring, le_div_iff₀ p]
  exact (le_of_eq (by ring)).trans this

omit [InnerProductSpace ℂ H] in
theorem An.shifts {R : ℝ} (hR : 0 ≤ R) {a : ℕ → H} (ha : An R a) (n : ℕ) : An R fun m => a (n + m) := by
  induction n with
  | zero => simpa using ha
  | succ n ih => simpa only [Nat.add_right_comm n 1, add_assoc] using ih.shift hR

omit [InnerProductSpace ℂ H] in
theorem An.mono {R R' : ℝ} (h : R ≤ R') {a : ℕ → H} (ha : An R a) : An R' a := fun r hr => ha r (h.trans_lt hr)

/-- The double series of two translations converges absolutely. -/
theorem An.double {R : ℝ} (hR : 0 ≤ R) {a : ℕ → H} (ha : An R a) {h k : ℝ} (hk : (|h| + |k|) * R < 1) :
    Summable fun p : ℕ × ℕ => ‖(co h p.1 * co k p.2) • a (p.1 + p.2)‖ := by
  obtain ⟨r, r1, r2⟩ : ∃ r > R, (|h| + |k|) * r < 1 := by
    have c : Tendsto (fun r => (|h| + |k|) * r) (𝓝[>] R) (𝓝 ((|h| + |k|) * R)) :=
      ((continuous_const.mul continuous_id).tendsto R).mono_left nhdsWithin_le_nhds
    obtain ⟨r, r1, r2⟩ := ((c.eventually (gt_mem_nhds hk)).and self_mem_nhdsWithin).exists
    exact ⟨r, r2, r1⟩
  have r0 : 0 < r := hR.trans_lt r1
  obtain ⟨C, hC⟩ := ha r r1
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  let g (p : ℕ × ℕ) : ℝ := |h| ^ p.1 / p.1 ! * (|k| ^ p.2 / p.2 !) * (C * (p.1 + p.2)! * r ^ (p.1 + p.2))
  have g0 (p) : 0 ≤ g p := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (f := g) (fun p => ?_) ?_
  · rw [norm_smul, norm_mul, norm_co, norm_co]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  · refine (sigmaAntidiagonalEquivProd.summable_iff (f := g)).1 ((summable_sigma_of_nonneg fun _ => g0 _).2 ?_)
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    have e (N : ℕ) : ∑' p : antidiagonal N, (g ∘ sigmaAntidiagonalEquivProd) ⟨N, p⟩ = C * ((|h| + |k|) * r) ^ N := by
      rw [tsum_fintype]
      change ∑ p : antidiagonal N, g p.1 = _
      rw [sum_coe_sort (antidiagonal N) g]
      have : ∀ p ∈ antidiagonal N, g p = |h| ^ p.1 / p.1 ! * (|k| ^ p.2 / p.2 !) * (C * N ! * r ^ N) := fun p hp => by
        simp only [g, mem_antidiagonal.1 hp]
      rw [sum_congr rfl this, ← sum_mul, exp_sum, mul_pow]
      have : (N ! : ℝ) ≠ 0 := by positivity
      field_simp; ring
    exact (summable_congr e).2 ((summable_geometric_of_lt_one (by positivity) r2).mul_left C)

variable [CompleteSpace H]

theorem An.summable {R : ℝ} (hR : 0 ≤ R) {a : ℕ → H} (ha : An R a) {h : ℝ} (hh : |h| * R < 1) (n : ℕ) :
    Summable fun m => co h m • a (n + m) := by
  have := ((ha.shifts hR n).double hR (h := 0) (k := h) (by simpa using hh)).of_norm.prod_factor 0
  simpa [co] using this

/-- The group law. -/
theorem An.comp {R : ℝ} (hR : 0 ≤ R) {a : ℕ → H} (ha : An R a) {h k : ℝ} (hk : (|h| + |k|) * R < 1) (n : ℕ) :
    HasSum (fun m => co h m • tau k a (n + m)) (tau (h + k) a n) := by
  have s := ((ha.shifts hR n).double hR hk).of_norm
  have e : ∑' p : ℕ × ℕ, (co h p.1 * co k p.2) • a (n + (p.1 + p.2)) = tau (h + k) a n := by
    rw [← sigmaAntidiagonalEquivProd.tsum_eq]
    refine ((sigmaAntidiagonalEquivProd.summable_iff.2 s).tsum_sigma' fun _ => (hasSum_fintype _).summable).trans ?_
    refine tsum_congr fun N => ?_
    rw [tsum_fintype]
    change ∑ p : antidiagonal N, (co h p.1.1 * co k p.1.2) • a (n + (p.1.1 + p.1.2)) = _
    rw [sum_coe_sort (antidiagonal N) fun p => (co h p.1 * co k p.2) • a (n + (p.1 + p.2)), ← co_add, sum_smul]
    exact sum_congr rfl fun p hp => by rw [mem_antidiagonal.1 hp]
  rw [← e]
  refine s.hasSum.prod_fiberwise fun m => ?_
  have k1 : |k| * R < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg h)) hR) hk
  simpa only [mul_smul, tau, add_assoc] using (ha.summable hR k1 (n + m)).hasSum.const_smul (co h m)

theorem An.tau_tau {R : ℝ} (hR : 0 ≤ R) {a : ℕ → H} (ha : An R a) {h k : ℝ} (hk : (|h| + |k|) * R < 1) :
    tau h (tau k a) = tau (h + k) a := funext fun n => (ha.comp hR hk n).tsum_eq

omit [CompleteSpace H] in
theorem tau_zero (a : ℕ → H) : tau 0 a = a := funext fun n => by
  rw [tau, tsum_eq_single 0 fun m hm => by simp [co, hm]]; simp [co]

omit [CompleteSpace H] in
theorem Sym.symm {a b : ℕ → H} (h : Sym a b) : Sym b a := fun m n => by
  rw [← inner_conj_symm, ← h n m, inner_conj_symm]

omit [CompleteSpace H] in
theorem Sym.move {a b : ℕ → H} (h : Sym a b) (m n j : ℕ) : ⟪a (m + j), b n⟫_ℂ = ⟪a m, b (n + j)⟫_ℂ := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [← add_assoc, h, ih, add_assoc, add_comm 1 j]

omit [CompleteSpace H] in
theorem hasSum_left {f : ℕ → H} {x : H} (h : HasSum f x) (y : H) : HasSum (fun n => ⟪f n, y⟫_ℂ) ⟪x, y⟫_ℂ := by
  have := (h.mapL (innerSL ℂ y)).star
  simpa using this

omit [CompleteSpace H] in
theorem hasSum_right {f : ℕ → H} {x : H} (h : HasSum f x) (y : H) : HasSum (fun n => ⟪y, f n⟫_ℂ) ⟪y, x⟫_ℂ := by
  simpa using h.mapL (innerSL ℂ y)

theorem adj {R : ℝ} (hR : 0 ≤ R) {a c : ℕ → H} (ha : An R a) {h : ℝ} (hh : |h| * R < 1) (s : Sym a c) (m n : ℕ) {y : H}
    (hy : HasSum (fun j => co (-h) j • c (n + j)) y) : ⟪tau h a m, c n⟫_ℂ = ⟪a m, y⟫_ℂ := by
  refine (hasSum_left (ha.summable hR hh m).hasSum (c n)).unique ?_
  convert hasSum_right hy (a m) using 2 with j
  rw [inner_smul_left, inner_smul_right, conj_co, s.move]

theorem Sym.tau {R : ℝ} (hR : 0 ≤ R) {a b : ℕ → H} (s : Sym a b) (ha : An R a) {h : ℝ} (hh : |h| * R < 1) : Sym (tau h a) b := fun m n => by
  refine (hasSum_left (ha.summable hR hh (m + 1)).hasSum (b n)).unique ?_
  convert hasSum_left (ha.summable hR hh m).hasSum (b (n + 1)) using 2 with j
  rw [inner_smul_left, inner_smul_left, ← s, Nat.add_right_comm]

/-- The jets on which the translations by `|h| < 1/(2R)` act. -/
structure Cl (R : ℝ) (a : ℕ → H) : Prop where
  nn : 0 ≤ R
  an : An R a
  sy : Sym a a

theorem Cl.norm {R : ℝ} {a : ℕ → H} (c : Cl R a) {h : ℝ} (hh : |h| * R < 1 / 2) (n : ℕ) : ‖tau h a n‖ = ‖a n‖ := by
  have h1 : |h| * R < 1 := by linarith
  have s := ((c.sy.tau c.nn c.an h1).symm)
  have e := adj c.nn c.an h1 s n n (c.an.comp c.nn (h := -h) (k := h) (by rw [abs_neg]; linarith) n)
  rw [neg_add_cancel, tau_zero, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖tau h a n‖ ^ 2 = ‖a n‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e'

theorem Cl.tau {R : ℝ} {a : ℕ → H} (c : Cl R a) {h : ℝ} (hh : |h| * R < 1 / 2) : Cl R (tau h a) := by
  have h1 : |h| * R < 1 := by linarith
  refine ⟨c.nn, fun r hr => ?_, ((c.sy.tau c.nn c.an h1).symm.tau c.nn c.an h1)⟩
  obtain ⟨C, hC⟩ := c.an r hr
  exact ⟨C, fun n => (c.norm hh n).trans_le (hC n)⟩

/-- Translation by `t` in `2^k` steps. -/
def T : ℕ → ℝ → (ℕ → H) → ℕ → H
  | 0, t, a => tau t a
  | k + 1, t, a => T k (t / 2) (T k (t / 2) a)

theorem half {R t : ℝ} {k : ℕ} (h : |t| * R < 2 ^ (k + 1) / 2) : |t / 2| * R < 2 ^ k / 2 := by
  rw [abs_div, abs_two]; rw [pow_succ] at h; linarith

theorem Cl.T {R : ℝ} {a : ℕ → H} (c : Cl R a) (k : ℕ) {t : ℝ} (h : |t| * R < 2 ^ k / 2) : Cl R (T k t a) ∧ ∀ n, ‖T k t a n‖ = ‖a n‖ := by
  induction k generalizing t a with
  | zero => rw [pow_zero] at h; exact ⟨c.tau h, c.norm h⟩
  | succ k ih =>
    obtain ⟨c1, n1⟩ := ih c (half h)
    obtain ⟨c2, n2⟩ := ih c1 (half h)
    exact ⟨c2, fun n => (n2 n).trans (n1 n)⟩

theorem Cl.T_succ {R : ℝ} {a : ℕ → H} (c : Cl R a) (k : ℕ) {t : ℝ} (h : |t| * R < 2 ^ k / 2) : Jet.T (k + 1) t a = Jet.T k t a := by
  induction k generalizing t a with
  | zero =>
    rw [pow_zero] at h
    change Jet.tau _ (Jet.tau _ _) = Jet.tau _ _
    rw [c.an.tau_tau c.nn (by rw [abs_div, abs_two]; linarith), add_halves]
  | succ k ih =>
    change Jet.T (k + 1) (t / 2) (Jet.T (k + 1) (t / 2) a) = Jet.T k (t / 2) (Jet.T k (t / 2) a)
    rw [ih c (half h), ih (c.T k (half h)).1 (half h)]

theorem Cl.T_add {R : ℝ} {a : ℕ → H} (c : Cl R a) (k : ℕ) {s t : ℝ} (h : (|s| + |t|) * R < 2 ^ k / 2) :
    Jet.T k (s + t) a = Jet.T k s (Jet.T k t a) := by
  induction k generalizing s t a with
  | zero => rw [pow_zero] at h; exact (c.an.tau_tau c.nn (by linarith)).symm
  | succ k ih =>
    have h' : (|s / 2| + |t / 2|) * R < 2 ^ k / 2 := by
      rw [abs_div, abs_two, abs_div, abs_two]; rw [pow_succ] at h; linarith
    have h1 : |t / 2| * R < 2 ^ k / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) c.nn) h'
    have h2 : |s / 2| * R < 2 ^ k / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) c.nn) h'
    have c1 := (c.T k h1).1
    have e : Jet.T k (s / 2) (Jet.T k (t / 2) (Jet.T k (t / 2) a)) = Jet.T k (t / 2) (Jet.T k (s / 2) (Jet.T k (t / 2) a)) := by
      rw [← ih c1 h', add_comm, ih c1 (by rwa [add_comm |t / 2|])]
    change Jet.T k ((s + t) / 2) (Jet.T k ((s + t) / 2) a) = Jet.T k (s / 2) (Jet.T k (s / 2) (Jet.T k (t / 2) (Jet.T k (t / 2) a)))
    rw [add_div, e, ih c h', ih (c1.T k h2).1 h']

end Recon.Jet
