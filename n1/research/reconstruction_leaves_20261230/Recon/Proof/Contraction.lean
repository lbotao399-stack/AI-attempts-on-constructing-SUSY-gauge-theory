import Recon.Stmt.Smooth
import Recon.Proof.Contraction1

/-!
# Node `Contraction` of `Stmt/Smooth.lean`

The finite formal sums of indices with the form `Σ conj (c a) c b K a b` are a semi-inner product space, and the shift is a
semigroup on it as in `Contraction1`.
-/

noncomputable section
open scoped ContDiff Topology
open Filter Set

namespace Recon.Contr

variable {I : Type}

/-- The form of a kernel on finite formal sums. -/
def form (K : I → I → ℂ) (x y : I →₀ ℂ) : ℂ := x.sum fun a c => y.sum fun b d => star c * d * K a b

variable (K : I → I → ℂ)

theorem form_add_left (x x' y : I →₀ ℂ) : form K (x + x') y = form K x y + form K x' y := by
  unfold form
  refine Finsupp.sum_add_index' (fun a => by simp) fun a c c' => ?_
  rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun b _ => by rw [star_add]; ring

theorem form_smul_left (r : ℂ) (x y : I →₀ ℂ) : form K (r • x) y = star r * form K x y := by
  unfold form
  rw [Finsupp.sum_smul_index' (fun a => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun b _ => by rw [smul_eq_mul, star_mul]; ring

theorem form_add_right (x y y' : I →₀ ℂ) : form K x (y + y') = form K x y + form K x y' := by
  unfold form
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun a _ => Finsupp.sum_add_index' (fun b => by simp) fun b c c' => by ring

theorem form_single (a b : I) (c d : ℂ) : form K (Finsupp.single a c) (Finsupp.single b d) = star c * d * K a b := by
  unfold form
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- The hypothesis of positivity. -/
def Pos : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → I), 0 ≤ (∑ a, ∑ b, star (c a) * c b * K (F a) (F b)).re ∧ (∑ a, ∑ b, star (c a) * c b * K (F a) (F b)).im = 0

variable {K}

theorem form_pos (h : Pos K) (x : I →₀ ℂ) : 0 ≤ (form K x x).re ∧ (form K x x).im = 0 := by
  have := h _ (fun i => x (x.support.equivFin.symm i)) (fun i => x.support.equivFin.symm i)
  have e : form K x x = ∑ a, ∑ b, star (x (x.support.equivFin.symm a)) * x (x.support.equivFin.symm b) *
      K (x.support.equivFin.symm a) (x.support.equivFin.symm b) := by
    unfold form Finsupp.sum
    beta_reduce
    rw [← Finset.sum_coe_sort, ← x.support.equivFin.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    beta_reduce
    rw [← Finset.sum_coe_sort, ← x.support.equivFin.symm.sum_comp]
  rwa [e]

/-- A form that is real on the diagonal is hermitian. -/
theorem form_symm (h : Pos K) (x y : I →₀ ℂ) : star (form K y x) = form K x y := by
  have sr (r : ℂ) (x y : I →₀ ℂ) : form K x (r • y) = r * form K x y := by
    unfold form
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [Finsupp.sum_smul_index' (fun a => by simp), Finsupp.mul_sum]; exact Finsupp.sum_congr fun b _ => by rw [smul_eq_mul]; ring
  have h1 := (form_pos h (x + y)).2
  have h2 := (form_pos h (x + Complex.I • y)).2
  have hx := (form_pos h x).2
  have hy := (form_pos h y).2
  simp only [form_add_left, form_add_right, form_smul_left, sr, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, hx, hy] at h1 h2
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]; linarith
  · simp only [Complex.star_def, Complex.conj_im]; linarith

/-- The semi-inner product. -/
def core (h : Pos K) : PreInnerProductSpace.Core ℂ (I →₀ ℂ) where
  inner := form K
  conj_inner_symm := form_symm h
  re_inner_nonneg x := (form_pos h x).1
  add_left := form_add_left K
  smul_left x y r := form_smul_left K r x y

/-- The shift on formal sums. -/
def shift (τ : ℝ → I → I) (t : ℝ) : (I →₀ ℂ) →ₗ[ℂ] (I →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ (τ t)

theorem shift_single (τ : ℝ → I → I) (t : ℝ) (a : I) (c : ℂ) : shift τ t (Finsupp.single a c) = Finsupp.single (τ t a) c := by
  simp [shift, Finsupp.mapDomain_single]

theorem form_zero_left (y : I →₀ ℂ) : form K 0 y = 0 := by simp [form]
theorem form_zero_right (x : I →₀ ℂ) : form K x 0 = 0 := by simp [form]

/-- A property of the matrix elements that is stable under sums holds when it holds for indices. -/
theorem induct {P : (I →₀ ℂ) → (I →₀ ℂ) → Prop} (z : ∀ y, P 0 y) (z' : ∀ x, P x 0) (a : ∀ x x' y, P x y → P x' y → P (x + x') y)
    (a' : ∀ x y y', P x y → P x y' → P x (y + y')) (s : ∀ a b c d, P (Finsupp.single a c) (Finsupp.single b d)) (x y : I →₀ ℂ) : P x y := by
  induction x using Finsupp.induction_linear with
  | zero => exact z y
  | add x x' h h' => exact a _ _ _ h h'
  | single i c =>
    induction y using Finsupp.induction_linear with
    | zero => exact z' _
    | add x x' h h' => exact a' _ _ _ h h'
    | single j d => exact s ..

end Recon.Contr

open Recon.Contr in
theorem Recon.Smooth.contraction : Recon.Smooth.Contraction := by
  intro l t ht
  refine ⟨4 * con l t, fun I K τ hp h0 hadd hsym hb hs a b => ?_⟩
  letI sn : SeminormedAddCommGroup (I →₀ ℂ) := @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ (core hp)
  letI ip : InnerProductSpace ℂ (I →₀ ℂ) :=
    letI : NormedSpace ℂ (I →₀ ℂ) := @InnerProductSpace.Core.toSeminormedSpace ℂ _ _ _ _ (core hp)
    { core hp with norm_sq_eq_re_inner := fun x => Real.sq_sqrt (form_pos hp x).1 }
  have e (x y : I →₀ ℂ) : @inner ℂ _ _ x y = form K x y := rfl
  have hn (a : I) : ‖(Finsupp.single a 1 : I →₀ ℂ)‖ = √(K a a).re := by
    change √(form K _ _).re = _
    rw [form_single]; simp
  have H : Semi (shift τ) := by
    refine ⟨fun x => ?_, fun s t hs ht x => ?_, fun t ht x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · rw [shift, show τ 0 = id from funext h0]; simp
    · simp only [shift, Finsupp.lmapDomain_apply]
      rw [← Finsupp.mapDomain_comp, show τ s ∘ τ t = τ (s + t) from funext (hadd s t hs ht)]
    · rw [e, e]
      refine induct (P := fun x y => form K (shift τ t x) y = form K x (shift τ t y)) (fun y => ?_) (fun x => ?_)
        (fun x x' y h h' => ?_) (fun x y y' h h' => ?_) (fun a b c d => ?_) x y
      · beta_reduce; rw [map_zero, form_zero_left, form_zero_left]
      · beta_reduce; rw [map_zero, form_zero_right, form_zero_right]
      · beta_reduce at h h' ⊢; rw [map_add, form_add_left, form_add_left, h, h']
      · beta_reduce at h h' ⊢; rw [map_add, form_add_right, form_add_right, h, h']
      · beta_reduce; rw [shift_single, shift_single, form_single, form_single, hsym t ht]
    · simp only [e]
      refine induct (P := fun x y => ∃ C : ℝ, ∀ t, 0 ≤ t → ‖form K x (shift τ t y)‖ ≤ C) (fun y => ?_) (fun x => ?_) (fun x x' y h h' => ?_)
        (fun x y y' h h' => ?_) (fun a b c d => ?_) x y
      · exact ⟨0, fun t _ => by rw [form_zero_left, norm_zero]⟩
      · exact ⟨0, fun t _ => by rw [map_zero, form_zero_right, norm_zero]⟩
      · obtain ⟨C, h⟩ := h; obtain ⟨C', h'⟩ := h'
        exact ⟨C + C', fun t ht => by rw [form_add_left]; exact norm_add_le_of_le (h t ht) (h' t ht)⟩
      · obtain ⟨C, h⟩ := h; obtain ⟨C', h'⟩ := h'
        exact ⟨C + C', fun t ht => by rw [map_add, form_add_right]; exact norm_add_le_of_le (h t ht) (h' t ht)⟩
      · obtain ⟨C, h⟩ := hb a b
        exact ⟨‖star c * d‖ * C, fun t ht => by rw [shift_single, form_single, norm_mul]; exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)⟩
    · simp only [e]
      refine induct (P := fun x y => ContDiffOn ℝ ∞ (fun t => form K x (shift τ t y)) (Ioi 0)) (fun y => ?_) (fun x => ?_) (fun x x' y h h' => ?_)
        (fun x y y' h h' => ?_) (fun a b c d => ?_) x y
      · simp only [form_zero_left]; exact contDiffOn_const
      · simp only [map_zero, form_zero_right]; exact contDiffOn_const
      · simp only [form_add_left]; exact h.add h'
      · simp only [map_add, form_add_right]; exact h.add h'
      · simp only [shift_single, form_single]; exact contDiffOn_const.mul (hs a b)
  have := H.bound l ht (Finsupp.single a 1) (Finsupp.single b 1)
  simp only [e, shift_single, form_single, hn, star_one, one_mul] at this
  exact this

example : Recon.Smooth.Contraction := Recon.Smooth.contraction
