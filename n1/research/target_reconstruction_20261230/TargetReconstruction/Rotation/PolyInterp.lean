import TargetReconstruction.Rotation.PolySplit

/-! # Interpolation at the end of a meridian -/

namespace TargetReconstruction.Rotation.Poly
open MeasureTheory Complex Filter Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

open Polynomial

private lemma interp (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Polynomial ℂ, f.natDegree ≤ d →
    ∀ B : ℝ, (∀ x : ℝ, 1 ≤ x → x ≤ 2 → ‖f.eval (x : ℂ)‖ ≤ B) → ‖f.eval 0‖ ≤ C * B := by
  classical
  obtain ⟨s,hs,hn⟩ := (Set.Icc_infinite (show (1:ℝ) < 2 by norm_num)).exists_subset_card_eq (d+1)
  refine ⟨∑ x ∈ s, ‖(Lagrange.basis s ofReal x).eval 0‖, by positivity, fun f hf B hb => ?_⟩
  have hf' : f.degree < ↑s.card := degree_le_natDegree.trans_lt (by rw [hn]; exact_mod_cast Nat.lt_succ_of_le hf)
  conv_lhs => rw [Lagrange.eq_interpolate (v := ofReal) ofReal_injective.injOn hf',
    Lagrange.interpolate_apply, eval_finsetSum]
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i hi => ?_
  rw [eval_mul, eval_C, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hb i (hs hi).1 (hs hi).2) (norm_nonneg _)

private def Fits (e : Dir) (r σ : ℝ) (p : MP) (d : ℕ) (f : Polynomial ℂ) :=
  f.natDegree ≤ 2*d ∧ ∀ x : ℝ, 0 < x →
    f.eval (x : ℂ) = (↑(x/r) : ℂ)^d * MvPolynomial.eval
      (pt (σ * I * Real.sinh (Real.log (r/x))) (Real.cosh (Real.log (r/x))) e) p

private def headPoly (W U T f : Polynomial ℂ) (a b : ℂ) (d : ℕ) :=
  W * f + U^(d+1) * C a + T * U^d * C b

lemma quad (η σ : ℝ) (hσ : σ^2 = 1) :
    (σ * I * (Real.sinh η : ℂ))^2 + (Real.cosh η : ℂ)^2 = 1 := by
  rw [mul_pow, mul_pow, I_sq, ← ofReal_pow, hσ, ofReal_one]
  have eq :  (Real.cosh η : ℂ)^2 - (Real.sinh η : ℂ)^2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq η
  linear_combination eq

private lemma step {r σ : ℝ} (hr : 0 < r) (hσ : σ^2 = 1) {e : Dir}
    {p L : MP} {d : ℕ} {a b : ℂ}
    (h : ∀ u t : ℂ, u^2+t^2 = 1 → MvPolynomial.eval (pt u t e) p =
      MvPolynomial.eval (pt u t e) L + u^(d+1)*a + t*u^d*b)
    {f : Polynomial ℂ} (hf : Fits e r σ L d f) :
    ∃ g, Fits e r σ p (d+1) g ∧ g.eval 0 = (σ * I / 2)^(d+1)*a + 1/2*(σ*I/2)^d*b := by
  let W : Polynomial ℂ := X * C (r:ℂ)⁻¹
  let U := C (σ * I / 2) * (1-W^2)
  let T := C (1/2 : ℂ) * (1+W^2)
  have hw : W.natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have hw2 : (W^2).natDegree ≤ 2 := by rw [natDegree_pow]; omega
  have hu : U.natDegree ≤ 2 := natDegree_mul_le.trans (by
    rw [natDegree_C, zero_add]; exact (natDegree_sub_le _ _).trans (max_le (by simp) hw2))
  have ht : T.natDegree ≤ 2 := natDegree_mul_le.trans (by
    rw [natDegree_C, zero_add]; exact (natDegree_add_le _ _).trans (max_le (by simp) hw2))
  refine ⟨headPoly W U T f a b d, ⟨?_, ?_⟩, by simp [headPoly,W,U,T]⟩
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · exact natDegree_mul_le.trans (by have := hf.1; omega)
      · apply natDegree_mul_le.trans
        rw [natDegree_C, add_zero, natDegree_pow, mul_comm]
        exact Nat.mul_le_mul_right _ hu
    · apply natDegree_mul_le.trans
      rw [natDegree_C, add_zero]
      apply natDegree_mul_le.trans
      rw [natDegree_pow, mul_comm d]
      have := Nat.mul_le_mul_right d hu
      omega
  · intro x hx
    have hw' : W.eval (x : ℂ) = ↑(x/r) := by simp [W,div_eq_mul_inv]; ring
    have xr : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have rr : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hu' : U.eval (x : ℂ) = (↑(x/r) : ℂ) * (σ*I*Real.sinh (Real.log (r/x))) := by
      simp only [U, eval_mul, eval_C, eval_sub, eval_one, eval_pow, hw', Real.sinh_eq,
        Real.exp_neg, Real.exp_log (by positivity : 0 < r/x)]
      push_cast
      field_simp
    have ht' : T.eval (x : ℂ) = (↑(x/r) : ℂ) * Real.cosh (Real.log (r/x)) := by
      simp only [T, eval_mul, eval_C, eval_add, eval_one, eval_pow, hw', Real.cosh_eq,
        Real.exp_neg, Real.exp_log (by positivity : 0 < r/x)]
      push_cast
      field_simp
    simp only [headPoly, eval_add, eval_mul, eval_pow, eval_C, hw', hu', ht', hf.2 x hx,
      h _ _ (quad _ _ hσ), mul_pow, pow_succ]
    ring

private lemma fit {e : Dir} (he : ‖e‖ = 1) {r σ : ℝ} (hr : 0 < r) (hσ : σ^2 = 1)
    {d : ℕ} {p : MP} (hp : p.totalDegree ≤ d) : ∃ f, Fits e r σ p d f := by
  induction d generalizing p with
  | zero =>
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)]
    exact ⟨C (MvPolynomial.coeff 0 p), by simp [Fits]⟩
  | succ d ih =>
    obtain ⟨L,hL,k⟩ := split hp
    obtain ⟨a,b,h⟩ := k e he
    obtain ⟨f,hf⟩ := ih hL
    obtain ⟨g,hg,_⟩ := step hr hσ h hf
    exact ⟨g,hg⟩


def Tube (p : MP) (r B : ℝ) := ∀ η, r / 2 ≤ Real.exp η → Real.exp η ≤ r →
  ∀ e : Dir, ‖e‖ = 1 → ‖at' p (tubePoint η e)‖ ≤ B

lemma coeff_bound (d : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (p L : MP), L.totalDegree ≤ d →
    ∀ r B : ℝ, 2 ≤ r → 0 ≤ B → Tube p r B →
    ∀ e : Dir, ‖e‖ = 1 → ∀ a b : ℂ, (∀ u t : ℂ, u^2+t^2 = 1 →
      MvPolynomial.eval (pt u t e) p = MvPolynomial.eval (pt u t e) L + u^(d+1)*a + t*u^d*b) →
      ‖a‖ + ‖b‖ ≤ M * B / r^(d+1) := by
  obtain ⟨C,hC,hi⟩ := interp (2*(d+1))
  refine ⟨2 * 2^(d+1) * C * 2^(d+1), by positivity, fun p L hL r B hr hB hp e he a b h => ?_⟩
  have hr0 : 0 < r := by linarith
  let N := C * ((2/r)^(d+1)*B)
  have sign (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
      ‖(σ * I / 2)^(d+1)*a + 1/2*(σ*I/2)^d*b‖ ≤ N := by
    have hσ : σ^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
    obtain ⟨f,hf⟩ := fit he hr0 hσ hL
    obtain ⟨g,hg,h0⟩ := step hr0 hσ h hf
    rw [← h0]
    apply hi g hg.1
    intro x hx hx'
    have hx0 : 0 < x := by linarith
    rw [hg.2 x hx0, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hx' hr0.le) _)
      _ (norm_nonneg _) (by positivity)
    let η := Real.log (r/x)
    have hexp : Real.exp η = r/x := Real.exp_log (by positivity)
    have H := hp η (by rw [hexp]; exact div_le_div_of_nonneg_left hr0.le hx0 hx')
      (by rw [hexp]; exact div_le_self hr0.le hx)
    rcases hs with rfl|rfl
    · simpa [at', tube_eq, η] using H e he
    · have eq : tubePoint η (-e) = pt ((↑(-1:ℝ) : ℂ) * I * Real.sinh η) (Real.cosh η) e := by
        rw [tube_eq]
        funext i
        cases i using Fin.lastCases
        · rw [pt_tm, pt_tm]
        · simp
      specialize H (-e) (by simpa)
      rw [eq] at H
      exact H
  have hpm (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
      ‖σ * I * a + b‖ ≤ 2^(d+1) * N := by
    have eq : (σ * I / 2)^(d+1)*a + 1/2*(σ*I/2)^d*b =
        (σ * I)^d * (σ * I * a + b) / 2^(d+1) := by rw [div_pow,div_pow,pow_succ,pow_succ]; ring
    have z := sign σ hs
    have ns : ‖(σ:ℂ)‖ = 1 := by rcases hs with rfl|rfl <;> simp
    rw [eq,norm_div,norm_mul,norm_pow,norm_mul,ns,norm_I,one_mul,one_pow,one_mul,
      norm_pow, norm_ofNat, div_le_iff₀ (by positivity), mul_comm N] at z
    exact z
  have hp' := hpm 1 (.inl rfl)
  have hm := hpm (-1) (.inr rfl)
  norm_num at hp' hm
  have ha := (norm_sub_le _ _).trans (add_le_add hp' hm)
  have hb := (norm_add_le _ _).trans (add_le_add hp' hm)
  rw [show I*a+b-(- (I*a)+b) = 2*I*a by ring,norm_mul,norm_mul,norm_I,norm_ofNat] at ha
  rw [show I*a+b+(- (I*a)+b) = 2*b by ring,norm_mul,norm_ofNat] at hb
  calc
    _ ≤ 2 * 2^(d+1) * N := by linarith
    _ = _ := by unfold N; rw [div_pow]; ring

