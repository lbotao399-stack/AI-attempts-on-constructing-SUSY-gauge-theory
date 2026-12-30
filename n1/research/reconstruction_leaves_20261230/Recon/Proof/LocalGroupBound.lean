import Recon.Proof.LocalGroupJet
import Recon.Proof.LocalGroupSmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # `LocalGroup`: the derivatives of a symmetric family are analytic jets

`g x = f(2s + x) + f(2s - x)` for `f(s + t) = ⟪v s, v t⟫` has positive even derivatives, and its odd ones vanish at zero.
So each even Taylor term at zero is at most `g`. -/

noncomputable section

open scoped InnerProductSpace Topology ComplexConjugate Nat
open Filter Complex Set

namespace Recon.Jet

theorem grow {r : ℝ} {G G' P P' : ℝ → ℝ} (hG : ∀ x ∈ Icc 0 r, HasDerivAt G (G' x) x) (hP : ∀ x ∈ Icc 0 r, HasDerivAt P (P' x) x)
    (le : ∀ x ∈ Icc 0 r, P' x ≤ G' x) (h0 : P 0 ≤ G 0) : ∀ x ∈ Icc 0 r, P x ≤ G x := fun x hx => by
  have d (y) (hy : y ∈ Icc 0 r) := (hG y hy).sub (hP y hy)
  have m := monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (f := fun x => G x - P x) (fun y hy => (d y hy).continuousAt.continuousWithinAt)
    (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    fun y hy => by rw [(d y (interior_subset hy)).deriv]; exact sub_nonneg.2 (le y (interior_subset hy))
  have := m ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  simp only at this
  linarith

theorem deriv_term (c : ℝ) (m : ℕ) (x : ℝ) : HasDerivAt (fun x : ℝ => c * x ^ (m + 1) / (m + 1)!) (c * x ^ m / m !) x := by
  have := ((hasDerivAt_pow (m + 1) x).const_mul c).div_const ((m + 1)! : ℝ)
  refine this.congr_deriv ?_
  have h1 : (m ! : ℝ) ≠ 0 := by positivity
  have h2 : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp; ring

/-- One even Taylor term is at most the function, if all even derivatives are positive and the odd ones vanish at zero. -/
theorem taylor_term {r : ℝ} (n : ℕ) (g : ℕ → ℝ → ℝ) (hg : ∀ k, ∀ x ∈ Icc 0 r, HasDerivAt (g k) (g (k + 1) x) x)
    (odd : ∀ k, g (2 * k + 1) 0 = 0) (even : ∀ k, ∀ x ∈ Icc 0 r, 0 ≤ g (2 * k) x) :
    ∀ x ∈ Icc 0 r, g (2 * n) 0 * x ^ (2 * n) / (2 * n)! ≤ g 0 x := by
  induction n generalizing g with
  | zero =>
    have h1 : ∀ x ∈ Icc 0 r, (0 : ℝ) ≤ g 1 x := grow (hg 1) (fun x _ => hasDerivAt_const x 0) (even 1) (odd 0).ge
    simpa using grow (hg 0) (fun x _ => hasDerivAt_const x (g 0 0)) h1 le_rfl
  | succ n ih =>
    have h2 := ih (fun k => g (k + 2)) (fun k => hg (k + 2)) (fun k => odd (k + 1)) fun k => even (k + 1)
    have h1 := grow (hg 1) (fun x _ => deriv_term (g (2 * n + 2) 0) (2 * n) x) h2 (by simp [odd 0])
    exact fun x hx => grow (hg 0) (fun x _ => deriv_term (g (2 * n + 2) 0) (2 * n + 1) x) h1 (by simpa using even 0 0 ⟨le_rfl, hx.1.trans hx.2⟩) x hx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem jets_sym {I J : Set ℝ} (oI : IsOpen I) (oJ : IsOpen J) {U V : ℕ → ℝ → H} (hU : ∀ n, ∀ s ∈ I, HasDerivAt (U n) (U (n + 1) s) s)
    (hV : ∀ n, ∀ s ∈ J, HasDerivAt (V n) (V (n + 1) s) s) (d : Dep I J (U 0) (V 0)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ J) :
    Sym (fun n => U n s) fun n => V n t := fun m n => (dep_all oI oJ hU hV d m n).swap oI oJ (hU m) (hV n) hs ht

theorem jets_analytic {J : Set ℝ} (oJ : IsOpen J) {V : ℕ → ℝ → H} (hV : ∀ n, ∀ s ∈ J, HasDerivAt (V n) (V (n + 1) s) s)
    (d : Dep J J (V 0) (V 0)) {s : ℝ} (hs : s ∈ J) : ∃ R, 0 ≤ R ∧ An R fun n => V n s := by
  obtain ⟨δ, δ0, b⟩ := Metric.isOpen_iff.1 oJ s hs
  obtain ⟨r, r0, hr⟩ := exists_between δ0
  have mem {x : ℝ} (hx : |x| ≤ r) : s + x ∈ J := b (by simpa [Real.dist_eq] using hx.trans_lt hr)
  have ab {x : ℝ} (hx : x ∈ Icc 0 r) : |x| ≤ r := by rw [abs_of_nonneg hx.1]; exact hx.2
  let f (k : ℕ) (x : ℝ) : ℝ := (⟪V 0 s, V k (s + x)⟫_ℂ).re
  have df (k) {x : ℝ} (hx : |x| ≤ r) : HasDerivAt (f k) (f (k + 1) x) x := by
    have := deriv_right (HasDerivAt.comp_const_add s x (hV k _ (mem hx))) (V 0 s)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x this
  have pos (k : ℕ) {x : ℝ} (hx : |x| ≤ r) : f (2 * k) x = ‖V k (s + x / 2)‖ ^ 2 := by
    have h2 : s + x / 2 ∈ J := mem (by rw [abs_div, abs_two]; linarith [abs_nonneg x])
    have e := (jets_sym oJ oJ hV hV d hs (mem hx)).move 0 k k
    simp only [zero_add] at e
    simp only [f]
    rw [two_mul, ← e, dep_all oJ oJ hV hV d k k s hs _ h2 _ (mem hx) _ h2 (by ring)]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have key (n : ℕ) := taylor_term (r := r) n (fun k x => f k x + (-1) ^ k * f k (-x)) (fun k x hx => ?_) (fun k => ?_) (fun k x hx => ?_)
    r ⟨r0.le, le_rfl⟩
  · set M := f 0 r + f 0 (-r)
    refine ⟨2 / r, by positivity, fun R hR => ⟨|M| + 1, fun n => ?_⟩⟩
    have k := key n
    have e0 := pos n (x := 0) (by simpa using r0.le)
    simp only [neg_zero, pow_mul, neg_one_sq, one_pow, one_mul, pow_zero, e0, zero_div, add_zero] at k
    have f1 : ((2 * n)! : ℝ) ≤ (2 ^ n) ^ 2 * (n ! : ℝ) ^ 2 := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n two_pos)
      rw [show 2 * n - n = n by omega] at h
      have h' : (2 * n).choose n ≤ 2 ^ (2 * n) := by
        rcases n.eq_zero_or_pos with rfl | h0
        · simp
        · exact (Nat.choose_le_two_pow _ _ (by omega)).le
      have : (2 * n)! ≤ (2 ^ n) ^ 2 * n ! ^ 2 := by
        rw [← h, mul_assoc, ← pow_two, ← pow_mul, mul_comm n 2]; exact Nat.mul_le_mul_right _ h'
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)] at k
    have M0 : (0 : ℝ) ≤ |M| := abs_nonneg M
    have k2 : ‖V n s‖ ^ 2 * (r ^ n) ^ 2 ≤ ((|M| + 1) * 2 ^ n * n !) ^ 2 := by
      calc ‖V n s‖ ^ 2 * (r ^ n) ^ 2 ≤ (‖V n s‖ ^ 2 + ‖V n s‖ ^ 2) * (r ^ 2) ^ n := by
            rw [← pow_mul, ← pow_mul, mul_comm n 2]; gcongr; linarith [sq_nonneg ‖V n s‖]
        _ ≤ M * (2 * n)! := k
        _ ≤ (|M| + 1) ^ 2 * ((2 ^ n) ^ 2 * (n ! : ℝ) ^ 2) := by
            refine mul_le_mul ((le_abs_self M).trans (by nlinarith)) f1 (by positivity) (by positivity)
        _ = _ := by ring
    rw [← mul_pow] at k2
    have k3 := (sq_le_sq₀ (by positivity) (by positivity)).1 k2
    rw [← le_div_iff₀ (by positivity)] at k3
    refine k3.trans ?_
    calc (|M| + 1) * 2 ^ n * n ! / r ^ n = (|M| + 1) * n ! * (2 / r) ^ n := by rw [div_pow]; ring
      _ ≤ _ := by gcongr
  · have h1 := df k (ab hx)
    have h2 : HasDerivAt (fun x => f k (-x)) (-f (k + 1) (-x)) x := by
      simpa using (df k (x := -x) (by rw [abs_neg]; exact ab hx)).scomp x (hasDerivAt_neg x)
    exact (h1.add (h2.const_mul ((-1) ^ k))).congr_deriv (by simp only [pow_succ]; ring)
  · simp [pow_succ, pow_mul]
  · have h1 := pos k (ab hx)
    have h2 := pos k (x := -x) (by rw [abs_neg]; exact ab hx)
    simp only [h1, h2, pow_mul, neg_one_sq, one_pow, one_mul]
    positivity

end Recon.Jet
