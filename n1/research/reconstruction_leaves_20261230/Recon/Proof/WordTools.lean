import Recon.Stmt.Free
import Recon.Proof.FreeTools

/-!
# Words in good letters, and invariants of the gauge group

* `Bi a b`: the polynomials of bidegree `(a, b)` in `μ, μ̄`; products, substitutions, induction on monomials (`bi_ind`).
* `lam_mem`, `lamb_mem`, `Ff_mem`, `Fbar_mem`: a letter with a polynomial of a good bidegree is in `Wd S`;
  `letter_ind`: every good letter is of this form.
* `wd_le` (words span), `wd_hom` (algebra maps that keep the weight), `wd_der` (derivations that shift it), `wd_disjoint`, `wd_union`, `wd_colour`.
  Products of `Wd` are in `FreeTools` (`mul_mem`).
* `Vec X`: `X c` transforms as a colour vector; `dot_inv`, `eps_inv`, `two_inv`, `three_inv`.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## Bidegrees -/

/-- The bidegree of the variables. -/
def bw : Fin 2 ⊕ Fin 2 → ℕ × ℕ := Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)
/-- The polynomials of the bidegree `(a, b)`. -/
def Bi (a b : ℕ) : Submodule ℂ Spin := MvPolynomial.weightedHomogeneousSubmodule ℂ bw (a, b)

variable {a b a' b' : ℕ} {p q : Spin}

theorem bi_mul (hp : p ∈ Bi a b) (hq : q ∈ Bi a' b') : p * q ∈ Bi (a + a') (b + b') := MvPolynomial.IsWeightedHomogeneous.mul hp hq
theorem bi_μ (α) : μ α ∈ Bi 1 0 := MvPolynomial.isWeightedHomogeneous_X ℂ bw (.inl α)
theorem bi_μb (α) : μb α ∈ Bi 0 1 := MvPolynomial.isWeightedHomogeneous_X ℂ bw (.inr α)
theorem bi_C (r : ℂ) : (MvPolynomial.C r : Spin) ∈ Bi 0 0 := MvPolynomial.isWeightedHomogeneous_C bw r
theorem bi_one : (1 : Spin) ∈ Bi 0 0 := MvPolynomial.isWeightedHomogeneous_one ℂ bw
theorem bi_pow (hp : p ∈ Bi a b) (n : ℕ) : p ^ n ∈ Bi (n * a) (n * b) := by
  induction n with
  | zero => simpa using bi_one
  | succ n ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact bi_mul ih hp
theorem bi_cast (hp : p ∈ Bi a b) (h : a = a') (h' : b = b') : p ∈ Bi a' b' := h ▸ h' ▸ hp

theorem weight_bw (m : Fin 2 ⊕ Fin 2 →₀ ℕ) : Finsupp.weight bw m = (m (.inl 0) + m (.inl 1), m (.inr 0) + m (.inr 1)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  ext <;> simp [Fintype.sum_sum_type, Fin.sum_univ_two, bw]

theorem bi_monomial (m : Fin 2 ⊕ Fin 2 →₀ ℕ) (r : ℂ) (h : m (.inl 0) + m (.inl 1) = a) (h' : m (.inr 0) + m (.inr 1) = b) :
    MvPolynomial.monomial m r ∈ Bi a b :=
  MvPolynomial.isWeightedHomogeneous_monomial bw m r (by rw [weight_bw, h, h'])

/-- A property of the monomials of one bidegree that passes to sums. -/
theorem bi_ind {C : Spin → Prop} (z : C 0) (add : ∀ p q, C p → C q → C (p + q))
    (mon : ∀ m r, m (.inl 0) + m (.inl 1) = a → m (.inr 0) + m (.inr 1) = b → C (MvPolynomial.monomial m r)) (hp : p ∈ Bi a b) : C p := by
  rw [p.as_sum]
  refine Finset.sum_induction _ C add z fun m hm => ?_
  have := (weight_bw m).symm.trans (hp (MvPolynomial.mem_support_iff.1 hm))
  exact mon m _ (congrArg Prod.fst this) (congrArg Prod.snd this)

theorem monomial_eq' (m : Fin 2 ⊕ Fin 2 →₀ ℕ) (r : ℂ) : (MvPolynomial.monomial m r : Spin) =
    MvPolynomial.C r * (μ 0 ^ m (.inl 0) * μ 1 ^ m (.inl 1) * (μb 0 ^ m (.inr 0) * μb 1 ^ m (.inr 1))) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fintype.prod_sum_type, Fin.prod_univ_two]

/-- A substitution that keeps the bidegree of the variables keeps all bidegrees. -/
theorem bi_map {φ : Spin →ₐ[ℂ] Spin} (h : ∀ α, φ (μ α) ∈ Bi 1 0) (h' : ∀ α, φ (μb α) ∈ Bi 0 1) (hp : p ∈ Bi a b) : φ p ∈ Bi a b := by
  refine bi_ind (C := fun p => φ p ∈ Bi a b) (by simp) (fun p q hp hq => by simpa using add_mem hp hq) (fun m r e e' => ?_) hp
  beta_reduce
  rw [monomial_eq', map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    ← MvPolynomial.algebraMap_eq, φ.commutes, MvPolynomial.algebraMap_eq]
  exact bi_cast (bi_mul (bi_C r) (bi_mul (bi_mul (bi_pow (h 0) _) (bi_pow (h 1) _)) (bi_mul (bi_pow (h' 0) _) (bi_pow (h' 1) _))))
    (by simpa using e) (by simpa using e')

theorem bi_rS (g) (hp : p ∈ Bi a b) : rS g p ∈ Bi a b :=
  bi_map (fun α => by rw [rS_μ]; exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (bi_μ β))
    (fun α => by rw [rS_μb]; exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (bi_μb β)) hp
theorem bi_r0 (hp : p ∈ Bi a b) : r0 p ∈ Bi a b :=
  bi_map (fun α => by rw [r0_μ]; exact bi_μ α) (fun α => by
    fin_cases α
    · exact (congrArg (· ∈ Bi 0 1) r0_μb0).mpr (zero_mem _)
    · exact (congrArg (· ∈ Bi 0 1) r0_μb1).mpr (bi_μb 1)) hp
theorem bi_div (hp : p ∈ Bi a (b + 1)) : div p ∈ Bi a b := by
  refine bi_ind (C := fun p => div p ∈ Bi a b) (by simp) (fun p q hp hq => by simpa using add_mem hp hq) (fun m r e e' => ?_) hp
  beta_reduce
  rw [div_monomial]
  split_ifs with h
  · exact zero_mem _
  · exact bi_monomial _ _ (by simpa using e) (by simp; omega)
theorem bi_div_zero (hp : p ∈ Bi a 0) : div p = 0 := by
  refine bi_ind (C := fun p => div p = 0) (by simp) (fun p q hp hq => by simp [hp, hq]) (fun m r e e' => ?_) hp
  beta_reduce
  rw [div_monomial, if_pos (by omega)]

/-! ## Letters -/

theorem poly_eq (l : Name) : l.poly = μ 0 ^ l.2.2.1 0 * μ 1 ^ l.2.2.1 1 * (μb 0 ^ l.2.2.2 0 * μb 1 ^ l.2.2.2 1) := by
  simp [Name.poly, Fin.prod_univ_two]
theorem poly_bi (l : Name) : l.poly ∈ Bi (l.2.2.1 0 + l.2.2.1 1) (l.2.2.2 0 + l.2.2.2 1) := by
  rw [poly_eq]
  exact bi_cast (bi_mul (bi_mul (bi_pow (bi_μ 0) _) (bi_pow (bi_μ 1) _)) (bi_mul (bi_pow (bi_μb 0) _) (bi_pow (bi_μb 1) _))) (by simp) (by simp)

variable {S S' : Set ℕ}

private theorem let_mem (t : Fin 4) (c : Fin 3) (f : Spin →ₗ[ℂ] Alg) (hf : ∀ a, Name.letter (t, c, a) = f (Name.poly (t, c, a)))
    (hp : p ∈ Bi a b) (g : (a : ℤ) - b = ![1, -1, 2, -2] t) (w : a + b + 2 ∈ S) : f p ∈ Wd S := by
  refine bi_ind (C := fun p => f p ∈ Wd S) (by simp) (fun p q hp hq => by simpa using add_mem hp hq) (fun m r e e' => ?_) hp
  let l : Name := (t, c, ![m (.inl 0), m (.inl 1)], ![m (.inr 0), m (.inr 1)])
  have : (MvPolynomial.monomial m r : Spin) = r • l.poly := by rw [monomial_eq', poly_eq, MvPolynomial.smul_eq_C_mul]; rfl
  beta_reduce
  rw [this, map_smul, ← hf]
  refine Submodule.smul_mem _ r (letter_mem ?_ ?_)
  · simp only [Name.Good, Fin.sum_univ_two, l]; rw [← g, ← e, ← e']; simp
  · simp only [Name.wt, Fin.sum_univ_two, l]
    simpa [e, e', add_assoc] using w

theorem lam_mem (c) (hp : p ∈ Bi a b) (g : a = b + 1) (w : a + b + 2 ∈ S) : lam c p ∈ Wd S :=
  let_mem 0 c (lamL c) (letter_lam c) hp (by subst g; simp) w
theorem lamb_mem (c) (hp : p ∈ Bi a b) (g : b = a + 1) (w : a + b + 2 ∈ S) : lamb c p ∈ Wd S :=
  let_mem 1 c (lambL c) (letter_lamb c) hp (by subst g; simp) w
theorem Ff_mem (c) (hp : p ∈ Bi a b) (g : a = b + 2) (w : a + b + 2 ∈ S) : Ff c p ∈ Wd S :=
  let_mem 2 c (FfL c) (letter_Ff c) hp (by subst g; simp) w
theorem Fbar_mem (c) (hp : p ∈ Bi a b) (g : b = a + 2) (w : a + b + 2 ∈ S) : Fbar c p ∈ Wd S :=
  let_mem 3 c (FbarL c) (letter_Fbar c) hp (by subst g; simp) w

/-- Every good letter is one of the four types with a polynomial of good bidegree; the first argument of `C` is the weight. -/
theorem letter_ind {C : ℕ → Alg → Prop} (h₀ : ∀ c n p, p ∈ Bi (n + 1) n → C (2 * n + 3) (lam c p))
    (h₁ : ∀ c n p, p ∈ Bi n (n + 1) → C (2 * n + 3) (lamb c p))
    (h₂ : ∀ c n p, p ∈ Bi (n + 2) n → C (2 * n + 4) (Ff c p)) (h₃ : ∀ c n p, p ∈ Bi n (n + 2) → C (2 * n + 4) (Fbar c p))
    {l : Name} (hl : l.Good) : C l.wt l.letter := by
  have hp := poly_bi l
  obtain ⟨t, c, i, j⟩ := l
  have g : ((i 0 + i 1 : ℕ) : ℤ) - (j 0 + j 1 : ℕ) = ![1, -1, 2, -2] t := by simpa [Name.Good, Fin.sum_univ_two] using hl
  have w : Name.wt (t, c, i, j) = i 0 + i 1 + (j 0 + j 1) + 2 := by simp [Name.wt, Fin.sum_univ_two]
  rw [w]
  dsimp only at hp
  generalize i 0 + i 1 = a at *
  generalize j 0 + j 1 = b at *
  fin_cases t <;> simp at g
  · obtain rfl : a = b + 1 := by omega
    rw [show b + 1 + b + 2 = 2 * b + 3 by ring]; exact h₀ c b _ hp
  · obtain rfl : b = a + 1 := by omega
    rw [show a + (a + 1) + 2 = 2 * a + 3 by ring]; exact h₁ c a _ hp
  · obtain rfl : a = b + 2 := by omega
    rw [show b + 2 + b + 2 = 2 * b + 4 by ring]; exact h₂ c b _ hp
  · obtain rfl : b = a + 2 := by omega
    rw [show a + (a + 2) + 2 = 2 * a + 4 by ring]; exact h₃ c a _ hp

theorem wt_ge {l : Name} (hl : l.Good) : 3 ≤ l.wt :=
  letter_ind (C := fun k _ => 3 ≤ k) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega) hl

/-! ## Words -/

@[simp] theorem word_nil : word [] = 1 := rfl
@[simp] theorem wt_nil : wt [] = 0 := rfl
theorem word_cons (l : Name) (L : List Name) : word (l :: L) = l.letter * word L := by simp [word]
theorem wt_cons (l : Name) (L : List Name) : wt (l :: L) = l.wt + wt L := by simp [wt]

/-- The words span `Wd S`. -/
theorem wd_le {P : Submodule ℂ Alg} (h : ∀ L, (∀ l ∈ L, Name.Good l) → wt L ∈ S → word L ∈ P) : Wd S ≤ P :=
  Submodule.span_le.2 fun _ ⟨L, hL, e⟩ => e ▸ h L hL.1 hL.2

theorem wd_union (S S' : Set ℕ) : Wd (S ∪ S') = Wd S ⊔ Wd S' := by
  rw [Wd, Wd, Wd, ← Submodule.span_union, ← Set.image_union]
  refine congrArg _ (congrArg _ ?_)
  ext L; simp only [Set.mem_setOf_eq, Set.mem_union]; tauto

/-- An algebra map that keeps the weight of good letters. -/
theorem hom_word {φ : Alg →ₐ[ℂ] Alg} (h : ∀ l : Name, l.Good → φ l.letter ∈ Wd {l.wt}) (L : List Name) (hL : ∀ l ∈ L, l.Good) :
    φ (word L) ∈ Wd {wt L} := by
  induction L with
  | nil => simpa using one_mem (S := {0}) rfl
  | cons l L ih =>
    rw [word_cons, map_mul, wt_cons]
    refine mul_mem ?_ (h l (hL l (by simp))) (ih fun l hl => hL l (by simp [hl]))
    rintro _ rfl _ rfl; rfl
theorem wd_hom {φ : Alg →ₐ[ℂ] Alg} (h : ∀ l : Name, l.Good → φ l.letter ∈ Wd {l.wt}) {x : Alg} (hx : x ∈ Wd S) : φ x ∈ Wd S :=
  wd_le (P := (Wd S).comap φ.toLinearMap) (fun L hL hw => Wd_mono (by simpa using hw) (hom_word h L hL)) hx

theorem wd_sg (σ : ℂ) {x : Alg} (hx : x ∈ Wd S) : sg σ x ∈ Wd S := by
  refine wd_hom (fun l hl => ?_) hx
  have : sg σ l.letter ∈ Submodule.span ℂ {l.letter} := by
    rw [Submodule.mem_span_singleton]
    obtain ⟨t, c, i⟩ := l
    fin_cases t
    · exact ⟨σ, (sg_od _ _).symm⟩
    · exact ⟨σ, (sg_od _ _).symm⟩
    · exact ⟨1, (one_smul _ _).trans (sg_ev _ _).symm⟩
    · exact ⟨1, (one_smul _ _).trans (sg_ev _ _).symm⟩
  exact (Submodule.span_singleton_le_iff_mem _ _).2 (letter_mem (S := {l.wt}) hl rfl) this

/-- A derivation that adds `n - m` to the weight of the letters in `P`; the image has no constant term. -/
theorem der_word {σ : ℂ} {D : Module.End ℂ Alg} (hD : IsDer σ D) {m n : ℕ} {P : Name → Prop} (hP : ∀ l, P l → l.Good)
    (h : ∀ l, P l → D l.letter ∈ Wd {k | 3 ≤ k ∧ k + m = l.wt + n}) (L : List Name) (hL : ∀ l ∈ L, P l) :
    D (word L) ∈ Wd {k | 3 ≤ k ∧ k + m = wt L + n} := by
  induction L with
  | nil => rw [word_nil, hD.one]; exact zero_mem _
  | cons l L ih =>
    have hl := hL l (by simp)
    have hL' : ∀ l ∈ L, P l := fun l hl => hL l (by simp [hl])
    rw [word_cons, hD, wt_cons]
    refine add_mem (mul_mem ?_ (wd_sg σ (letter_mem (S := {l.wt}) (hP l hl) rfl)) (ih hL'))
      (mul_mem ?_ (h l hl) (word_mem (S := {wt L}) (fun l hl => hP l (hL' l hl)) rfl))
    · rintro _ rfl k ⟨hk, e⟩; exact ⟨by omega, by omega⟩
    · rintro k ⟨hk, e⟩ _ rfl; exact ⟨by omega, by omega⟩
theorem wd_der {σ : ℂ} {D : Module.End ℂ Alg} (hD : IsDer σ D) {m n : ℕ}
    (h : ∀ l : Name, l.Good → D l.letter ∈ Wd {k | 3 ≤ k ∧ k + m = l.wt + n}) {x : Alg} (hx : x ∈ Wd S) :
    D x ∈ Wd {k | 3 ≤ k ∧ ∃ j ∈ S, k + m = j + n} :=
  wd_le (P := (Wd {k | 3 ≤ k ∧ ∃ j ∈ S, k + m = j + n}).comap D) (fun L hL hw => Wd_mono (S := {k | 3 ≤ k ∧ k + m = wt L + n})
    (S' := {k | 3 ≤ k ∧ ∃ j ∈ S, k + m = j + n}) (fun _ hk => ⟨hk.1, _, hw, hk.2⟩) (der_word hD (P := Name.Good) (fun _ => id) h L hL)) hx

/-- Parts of different weights are independent. -/
theorem wd_disjoint (h : Disjoint S S') : Disjoint (Wd S) (Wd S') := by
  have ind : iSupIndep fun k : ℕ => Module.End.eigenspace scale.toLinearMap ((2 : ℂ) ^ k) :=
    (Module.End.eigenspaces_iSupIndep scale.toLinearMap).comp fun a b h => by
      have : ((2 ^ a : ℕ) : ℂ) = (2 ^ b : ℕ) := by push_cast; exact h
      exact Nat.pow_right_injective le_rfl (Nat.cast_injective this)
  have mem (S : Set ℕ) : Wd S ≤ ⨆ k ∈ S, Module.End.eigenspace scale.toLinearMap ((2 : ℂ) ^ k) := wd_le fun L _ h =>
    Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h (Module.End.mem_eigenspace_iff.2 (scale_word L)))
  exact (ind.disjoint_compl S).mono (mem S) ((Wd_mono fun k hk hk' => Set.disjoint_left.1 h hk' hk).trans (mem Sᶜ))

theorem wd_colour (R : Matrix (Fin 3) (Fin 3) ℝ) {x : Alg} (hx : x ∈ Wd S) : colour R x ∈ Wd S := by
  refine wd_hom (fun l hl => ?_) hx
  refine letter_ind (C := fun k x => colour R x ∈ Wd {k}) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) hl <;>
    beta_reduce
  · rw [colour_lam]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (lam_mem c hp rfl (by simp; ring))
  · rw [colour_lamb]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (lamb_mem c hp rfl (by simp; ring))
  · rw [colour_Ff]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Ff_mem c hp rfl (by simp; ring))
  · rw [colour_Fbar]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Fbar_mem c hp rfl (by simp; ring))

/-! ## Invariants -/

theorem inv_iff {x : Alg} : x ∈ Inv ↔ ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, colour R x = x := by
  simp [Inv, Submodule.mem_iInf, LinearMap.mem_eqLocus]
theorem inv_one : (1 : Alg) ∈ Inv := inv_iff.2 fun _ => map_one _
theorem inv_mul {x y : Alg} (hx : x ∈ Inv) (hy : y ∈ Inv) : x * y ∈ Inv := inv_iff.2 fun R => by rw [map_mul, inv_iff.1 hx, inv_iff.1 hy]
/-- A map that commutes with the gauge group keeps the invariants. -/
theorem inv_map {T : Alg → Alg} (h : ∀ R x, colour R (T x) = T (colour R x)) {x : Alg} (hx : x ∈ Inv) : T x ∈ Inv :=
  inv_iff.2 fun R => by rw [h, inv_iff.1 hx]

/-- `X` transforms as a vector of colours. -/
def Vec (X : Fin 3 → Alg) : Prop := ∀ (R : Matrix (Fin 3) (Fin 3) ℝ) c, colour R (X c) = ∑ c', (R c' c : ℂ) • X c'
theorem vec_lam (p) : Vec fun c => lam c p := fun R c => colour_lam R c p
theorem vec_lamb (p) : Vec fun c => lamb c p := fun R c => colour_lamb R c p
theorem vec_Ff (p) : Vec fun c => Ff c p := fun R c => colour_Ff R c p
theorem vec_Fbar (p) : Vec fun c => Fbar c p := fun R c => colour_Fbar R c p
theorem vec_nm (t : Ty) : Vec fun c => (t.nm c).letter := by
  obtain ⟨t, a⟩ := t
  fin_cases t
  · exact vec_lam (Name.poly (0, 0, a))
  · exact vec_lamb (Name.poly (1, 0, a))
  · exact vec_Ff (Name.poly (2, 0, a))
  · exact vec_Fbar (Name.poly (3, 0, a))

variable {X Y Z : Fin 3 → Alg}

/-- The contraction with `δ`. -/
theorem dot_inv (hX : Vec X) (hY : Vec Y) : ∑ c, X c * Y c ∈ Inv := inv_iff.2 fun R => by
  have o (i j : Fin 3) : ∑ c, (R.1 i c : ℂ) * (R.1 j c : ℂ) = if i = j then 1 else 0 := by
    have := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 R.2).1) i) j
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
    rw [← Complex.ofReal_one, ← Complex.ofReal_zero, ← apply_ite Complex.ofReal, ← this]; push_cast; rfl
  calc colour R (∑ c, X c * Y c) = ∑ c, ∑ i, ∑ j, ((R.1 i c : ℂ) * (R.1 j c : ℂ)) • (X i * Y j) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_mul, hX, hY, Finset.sum_mul_sum]; simp only [smul_mul_smul_comm]
    _ = ∑ i, ∑ j, (∑ c, (R.1 i c : ℂ) * (R.1 j c : ℂ)) • (X i * Y j) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; simp only [Finset.sum_smul]
    _ = _ := by simp [o]

private theorem eps_det (R : Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → Fin 3) :
    ∑ p : Equiv.Perm (Fin 3), (Equiv.Perm.sign p : ℂ) * ((R (f 0) (p 0) : ℂ) * R (f 1) (p 1) * R (f 2) (p 2)) = ((R.submatrix f id).det : ℂ) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  push_cast
  simp [Fin.prod_univ_three]

/-- The contraction with `ε`. -/
theorem eps_inv (hX : Vec X) (hY : Vec Y) (hZ : Vec Z) :
    ∑ p : Equiv.Perm (Fin 3), (Equiv.Perm.sign p : ℂ) • (X (p 0) * Y (p 1) * Z (p 2)) ∈ Inv := inv_iff.2 fun R => by
  have d : R.1.det = 1 := (mem_specialOrthogonalGroup_iff.1 R.2).2
  have three (T : Fin 3 → Fin 3 → Fin 3 → Alg) : ∑ i, ∑ j, ∑ k, T i j k = ∑ f : Fin 3 → Fin 3, T (f 0) (f 1) (f 2) := by
    simp only [← (Fin.consEquiv fun _ : Fin 3 => Fin 3).sum_comp, ← (Fin.consEquiv fun _ : Fin 2 => Fin 3).sum_comp,
      ← (Fin.consEquiv fun _ : Fin 1 => Fin 3).sum_comp, Fintype.sum_prod_type]
    simp; rfl
  calc colour R (∑ p : Equiv.Perm (Fin 3), (Equiv.Perm.sign p : ℂ) • (X (p 0) * Y (p 1) * Z (p 2)))
      = ∑ p : Equiv.Perm (Fin 3), ∑ f : Fin 3 → Fin 3, ((Equiv.Perm.sign p : ℂ) * ((R.1 (f 0) (p 0) : ℂ) * R.1 (f 1) (p 1) * R.1 (f 2) (p 2))) •
          (X (f 0) * Y (f 1) * Z (f 2)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, map_mul, map_mul, hX, hY, hZ, Finset.sum_mul_sum, Finset.sum_mul, Finset.smul_sum,
          ← three fun i j k => ((Equiv.Perm.sign p : ℂ) * ((R.1 i (p 0) : ℂ) * R.1 j (p 1) * R.1 k (p 2))) • (X i * Y j * Z k)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
    _ = ∑ f : Fin 3 → Fin 3, ((R.1.submatrix f id).det : ℂ) • (X (f 0) * Y (f 1) * Z (f 2)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
        rw [← eps_det, Finset.sum_smul]
    _ = _ := by
        symm
        refine Finset.sum_of_injOn (fun p : Equiv.Perm (Fin 3) => (p : Fin 3 → Fin 3)) (fun p _ q _ h => DFunLike.coe_injective h)
          (by simp) (fun f _ hf => ?_)
          fun p _ => ?_
        · have : ¬ Function.Injective f := fun h => hf ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 h), by simp, rfl⟩
          simp only [Function.Injective, not_forall] at this
          obtain ⟨i, j, e, ne⟩ := this
          rw [Matrix.det_zero_of_row_eq ne (by ext k; simp [e])]; simp
        · have := Matrix.det_permute p R.1
          rw [d, mul_one] at this
          rw [this]; simp

theorem two_inv (s t : Ty) : two s t ∈ Inv := dot_inv (vec_nm s) (vec_nm t)
theorem three_inv (s t r : Ty) : three s t r ∈ Inv := by
  have := eps_inv (vec_nm s) (vec_nm t) (vec_nm r)
  beta_reduce at this
  unfold three
  convert this

theorem two_wd {s t : Ty} (hs : (s.nm 0).Good) (ht : (t.nm 0).Good) (h : (s.nm 0).wt + (t.nm 0).wt ∈ S) : two s t ∈ Wd S :=
  Submodule.sum_mem _ fun c _ => mul_mem (S := {(s.nm 0).wt}) (S' := {(t.nm 0).wt}) (by rintro _ rfl _ rfl; exact h)
    (letter_mem (l := s.nm c) hs rfl) (letter_mem (l := t.nm c) ht rfl)
theorem three_wd {s t r : Ty} (hs : (s.nm 0).Good) (ht : (t.nm 0).Good) (hr : (r.nm 0).Good) (h : (s.nm 0).wt + (t.nm 0).wt + (r.nm 0).wt ∈ S) :
    three s t r ∈ Wd S := by
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  have a : (s.nm (p 0)).letter ∈ Wd {(s.nm 0).wt} := letter_mem hs rfl
  have b : (t.nm (p 1)).letter ∈ Wd {(t.nm 0).wt} := letter_mem ht rfl
  have c : (r.nm (p 2)).letter ∈ Wd {(r.nm 0).wt} := letter_mem hr rfl
  have ab : (s.nm (p 0)).letter * (t.nm (p 1)).letter ∈ Wd {(s.nm 0).wt + (t.nm 0).wt} := mul_mem (by rintro _ rfl _ rfl; rfl) a b
  exact mul_mem (by rintro _ rfl _ rfl; exact h) ab c

end Recon.Free
