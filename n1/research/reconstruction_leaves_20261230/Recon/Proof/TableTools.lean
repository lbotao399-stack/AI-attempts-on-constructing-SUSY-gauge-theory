import Recon.Stmt.FreeScalar
import Recon.Proof.SortTools

/-!
# Tools for the tables of invariants with two and three letters

* `lt t c p`: the letter of type `t` with colour `c` and polynomial `p`; `tw`, `th`: the contractions of two and three letters with polynomials,
  so that
  `two s t = tw ..`, `three s t u = th ..` (`two_eq`, `three_eq`).
* `tw_inv`, `th_inv`: they are invariant; `two_low`, `three_low`: contractions of good types are in `Low N`.
* `tw_swap`, `th_swap₁`, `th_swap₂`: exchange of the letters; `tw_same`, `th_same`: zero for equal letters.
* `rotA_tw`, `red_tw`, ...: the maps on contractions.
* `eps` (the constant term), `oo2`, `ee2`, `oe2`, `ev_lt`: numbers that show that a contraction of two letters is not zero.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free.Tab

/-! ## Letters and contractions with polynomials -/

/-- The letter of type `t` with colour `c`, linear in the polynomial. -/
def ltL (t : Fin 4) (c : Fin 3) : Spin →ₗ[ℂ] Alg := ![lamL c, lambL c, FfL c, FbarL c] t
abbrev lt (t : Fin 4) (c : Fin 3) (p : Spin) : Alg := ltL t c p
/-- The polynomial of a type. -/
def pol (a : (Fin 2 → ℕ) × (Fin 2 → ℕ)) : Spin := (∏ α, μ α ^ a.1 α) * ∏ α, μb α ^ a.2 α

theorem letter_eq (t : Ty) (c : Fin 3) : (t.nm c).letter = lt t.1 c (pol t.2) := by
  obtain ⟨t, a⟩ := t; fin_cases t <;> rfl
theorem pol_eq (a b i j : ℕ) : pol (![a, b], ![i, j]) = μ 0 ^ a * μ 1 ^ b * (μb 0 ^ i * μb 1 ^ j) := by simp [pol, Fin.prod_univ_two]

theorem lt0 (c p) : lt 0 c p = lam c p := rfl
theorem lt1 (c p) : lt 1 c p = lamb c p := rfl
theorem lt2 (c p) : lt 2 c p = Ff c p := rfl
theorem lt3 (c p) : lt 3 c p = Fbar c p := rfl

/-- The contraction with `δ`. -/
def tw (s t : Fin 4) (p q : Spin) : Alg := ∑ c, lt s c p * lt t c q
/-- The contraction with `ε`. -/
def th (s t u : Fin 4) (p q r : Spin) : Alg := ∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℂ) • (lt s (π 0) p * lt t (π 1) q * lt u (π 2) r)

theorem two_eq (s t : Ty) : two s t = tw s.1 t.1 (pol s.2) (pol t.2) := by simp only [two, tw, letter_eq]
theorem three_eq (s t u : Ty) : three s t u = th s.1 t.1 u.1 (pol s.2) (pol t.2) (pol u.2) := by simp only [three, th, letter_eq]

variable (s t u : Fin 4) (p p' q q' r : Spin) (a : ℂ)

theorem tw_smul₁ : tw s t (a • p) q = a • tw s t p q := by simp only [tw, lt, map_smul, smul_mul_assoc, Finset.smul_sum]
theorem tw_smul₂ : tw s t p (a • q) = a • tw s t p q := by simp only [tw, lt, map_smul, mul_smul_comm, Finset.smul_sum]
theorem tw_add₁ : tw s t (p + p') q = tw s t p q + tw s t p' q := by simp only [tw, lt, map_add, add_mul, Finset.sum_add_distrib]
theorem tw_add₂ : tw s t p (q + q') = tw s t p q + tw s t p q' := by simp only [tw, lt, map_add, mul_add, Finset.sum_add_distrib]
theorem tw_neg₁ : tw s t (-p) q = -tw s t p q := by simp only [tw, lt, map_neg, neg_mul, Finset.sum_neg_distrib]
theorem tw_neg₂ : tw s t p (-q) = -tw s t p q := by simp only [tw, lt, map_neg, mul_neg, Finset.sum_neg_distrib]
theorem tw_sub₁ : tw s t (p - p') q = tw s t p q - tw s t p' q := by rw [sub_eq_add_neg, tw_add₁, tw_neg₁, ← sub_eq_add_neg]
theorem tw_sub₂ : tw s t p (q - q') = tw s t p q - tw s t p q' := by rw [sub_eq_add_neg, tw_add₂, tw_neg₂, ← sub_eq_add_neg]
theorem tw_zero₁ : tw s t 0 q = 0 := by simp [tw]
theorem tw_zero₂ : tw s t p 0 = 0 := by simp [tw]

/-! ## Invariance -/

theorem colour_lt (R : Matrix (Fin 3) (Fin 3) ℝ) (c) : colour R (lt t c p) = ∑ c', (R c' c : ℂ) • lt t c' p := by
  fin_cases t
  exacts [colour_lam R c p, colour_lamb R c p, colour_Ff R c p, colour_Fbar R c p]

theorem colour_one (x : Alg) : colour 1 x = x :=
  hom_ext (ψ := .id ℂ _) (fun l => by rw [colour_ev]; simp [Matrix.one_apply]) (fun l => by rw [colour_od]; simp [Matrix.one_apply]) x

theorem mem_inv {x : Alg} (h : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, colour R x = x) : x ∈ Inv :=
  Submodule.mem_iInf _ |>.2 fun R => by rw [LinearMap.mem_eqLocus]; exact h R R.2
theorem of_inv {x : Alg} (h : x ∈ Inv) {R} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : colour R x = x :=
  LinearMap.mem_eqLocus.1 ((Submodule.mem_iInf _).1 h ⟨R, hR⟩)

theorem tw_inv : tw s t p q ∈ Inv := mem_inv fun R hR => by
  have o : R * Rᵀ = 1 :=
      by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
  have o' (i j : Fin 3) : ∑ c, (R i c : ℂ) * R j c = if i = j then 1 else 0 := by
    have := congrFun (congrFun o i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply] at this
    split_ifs at this ⊢ <;> exact_mod_cast this
  simp only [tw, map_sum, map_mul, colour_lt, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, o', ite_smul, one_smul, zero_smul]
  simp

theorem colour_th (R : Matrix (Fin 3) (Fin 3) ℝ) : colour R (th s t u p q r) =
    ∑ i, ∑ j, ∑ k, (((1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix ![i, j, k] id).det * R.det : ℂ) • (lt s i p * lt t j q * lt u k r) := by
  have d (i j k : Fin 3) : (((1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix ![i, j, k] id).det * R.det : ℂ) =
      ∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℂ) * ((R i (π 0) : ℂ) * R j (π 1) * R k (π 2)) := by
    rw [← ofReal_mul, ← Matrix.det_mul, show (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix ![i, j, k] id * R = R.submatrix ![i, j, k] id by
      ext x y; fin_cases x <;> simp [Matrix.mul_apply, Matrix.one_apply], ← Matrix.det_transpose, Matrix.det_apply']
    push_cast
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [Fin.prod_univ_three]
  have m (a b c : Fin 3 → ℂ) (f g h : Fin 3 → Alg) : (∑ i, a i • f i) * (∑ j, b j • g j) * (∑ k, c k • h k) =
      ∑ i, ∑ j, ∑ k, (a i * b j * c k) • (f i * g j * h k) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_smul_comm, smul_mul_smul_comm]
  simp only [d, th, map_sum, map_smul, map_mul, colour_lt, m, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

theorem th_inv : th s t u p q r ∈ Inv := mem_inv fun R hR => by
  have h := colour_th s t u p q r 1
  rw [colour_one] at h
  rw [colour_th, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2, h, Matrix.det_one]

/-- Contractions of good types are in `Low`. -/
theorem two_low {N : ℕ} {s t : Ty} (hs : s.Good) (ht : t.Good) (h : s.wt + t.wt ≤ N) : two s t ∈ Low N := by
  rw [low_eq]
  refine ⟨sum_mem fun c _ => ?_, by rw [two_eq]; exact tw_inv _ _ _ _⟩
  have : 3 ≤ s.wt := good_wt hs
  exact mul_mem (S := {s.wt}) (S' := {t.wt}) (by rintro _ rfl _ rfl; exact ⟨by omega, h⟩) (letter_mem hs rfl) (letter_mem ht rfl)
theorem three_low {N : ℕ} {s t u : Ty} (hs : s.Good) (ht : t.Good) (hu : u.Good) (h : s.wt + t.wt + u.wt ≤ N) : three s t u ∈ Low N := by
  rw [low_eq]
  refine ⟨sum_mem fun π _ => Submodule.smul_mem _ _ ?_, by rw [three_eq]; exact th_inv _ _ _ _ _ _⟩
  have : 3 ≤ s.wt := good_wt hs
  exact mul_mem (S := {s.wt + t.wt}) (S' := {u.wt}) (by rintro _ rfl _ rfl; exact ⟨by omega, h⟩)
    (mul_mem (S := {s.wt}) (S' := {t.wt}) (by rintro _ rfl _ rfl; rfl) (letter_mem hs rfl) (letter_mem ht rfl)) (letter_mem hu rfl)

/-! ## Exchange of letters -/

/-- The sign of an exchange. -/
def sn (s t : Fin 4) : ℂ := if s < 2 ∧ t < 2 then -1 else 1

theorem lt_parity (c) : (s < 2 ∧ ∃ l, lt s c p = od l) ∨ (¬ s < 2 ∧ ∃ l, lt s c p = ev l) := by
  fin_cases s
  exacts [.inl ⟨by decide, _, rfl⟩, .inl ⟨by decide, _, rfl⟩, .inr ⟨by decide, _, rfl⟩, .inr ⟨by decide, _, rfl⟩]
theorem lt_comm (c d) : lt s c p * lt t d q = sn s t • (lt t d q * lt s c p) := by
  rcases lt_parity s p c with ⟨hs, l, e⟩ | ⟨hs, l, e⟩ <;> rcases lt_parity t q d with ⟨ht, m, e'⟩ | ⟨ht, m, e'⟩ <;>
    simp only [sn, hs, ht, e, e', and_self, and_true, true_and, and_false, false_and, if_true, if_false, one_smul, neg_one_smul]
  exacts [od_od _ _, (ev_od _ _).symm, ev_od _ _, ev_ev _ _]

theorem tw_swap : tw s t p q = sn s t • tw t s q p := by
  rw [tw, tw, Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ => lt_comm _ _ _ _ _ _
theorem tw_same (h : s < 2) : tw s s p p = 0 := by
  have := tw_swap s s p p
  rw [sn, if_pos ⟨h, h⟩, neg_one_smul] at this
  exact (self_eq_neg ℂ Alg).1 this

theorem th_swap₁ : th s t u p q r = -sn s t • th t s u q p r := by
  rw [th, th, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Fin 3) 1))]
  refine Finset.sum_congr rfl fun π _ => ?_
  have e : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide), Equiv.Perm.mul_apply,
      Equiv.swap_apply_left,
    Equiv.swap_apply_right, e, lt_comm s t p q]
  rw [smul_mul_assoc, smul_smul, smul_smul]; congr 1; push_cast; ring
theorem th_swap₂ : th s t u p q r = -sn t u • th s u t p r q := by
  rw [th, th, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (1 : Fin 3) 2))]
  refine Finset.sum_congr rfl fun π _ => ?_
  have e : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (show (1 : Fin 3) ≠ 2 by decide), Equiv.Perm.mul_apply,
      Equiv.swap_apply_left,
    Equiv.swap_apply_right, e, mul_assoc, lt_comm t u q r]
  rw [mul_smul_comm, smul_smul, smul_smul]; congr 1; push_cast; ring
theorem sn_even (h : 2 ≤ s) : sn s t = 1 := by rw [sn, if_neg fun c => absurd c.1 (not_lt.2 h)]
theorem th_same₁ (h : 2 ≤ s) : th s s u p p r = 0 := by
  have := th_swap₁ s s u p p r
  rw [sn_even _ _ h, neg_one_smul] at this
  exact (self_eq_neg ℂ Alg).1 this
theorem th_same₂ (h : 2 ≤ t) : th s t t p q q = 0 := by
  have := th_swap₂ s t t p q q
  rw [sn_even _ _ h, neg_one_smul] at this
  exact (self_eq_neg ℂ Alg).1 this

/-! ## The maps on contractions -/

theorem rotA_lt (g) (c) : rotA g (lt t c p) = lt t c (rS g p) := by
  fin_cases t
  exacts [rotA_lam g c p, rotA_lamb g c p, rotA_Ff g c p, rotA_Fbar g c p]
theorem rotA_tw (g) : rotA g (tw s t p q) = tw s t (rS g p) (rS g q) := by simp only [tw, map_sum, map_mul, rotA_lt]
theorem rotA_th (g) : rotA g (th s t u p q r) = th s t u (rS g p) (rS g q) (rS g r) := by simp only [th, map_sum, map_smul, map_mul, rotA_lt]

/-- The part of a letter in the cohomology. -/
def rd (p : Spin) : Spin := if t = 0 ∨ t = 3 then r0 p else 0
theorem red_lt (c) : red (lt t c p) = lt t c (rd t p) := by
  have z (t c) : lt t c 0 = 0 := map_zero _
  fin_cases t
  · exact red_lam c p
  · exact (red_lamb c p).trans (z 1 c).symm
  · exact (red_Ff c p).trans (z 2 c).symm
  · exact red_Fbar c p
theorem red_tw : red (tw s t p q) = tw s t (rd s p) (rd t q) := by simp only [tw, map_sum, map_mul, red_lt]
theorem red_th : red (th s t u p q r) = th s t u (rd s p) (rd t q) (rd u r) := by simp only [th, map_sum, map_smul, map_mul, red_lt]

/-! ## Numbers -/

/-- The constant term. -/
def eps : Alg →ₐ[ℂ] ℂ := lift 0 0 (by simp [Com])

/-- A linear function of the letters of type `t` and colour `c`: the value of the polynomial at the point `x`. -/
def vl (t : Fin 4) (c : Fin 3) (x : Fin 2 ⊕ Fin 2 → ℂ) : Lett →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval x).toLinearMap ∘ₗ (if t = 0 ∨ t = 2 then .fst ℂ _ _ else .snd ℂ _ _) ∘ₗ .proj c

variable (b b' f f' : Lett →ₗ[ℂ] ℂ) (l m : Lett)
theorem annE1 : annE f (1 : Alg) = 0 := by simpa using annE_one (W := Lett) f 1
theorem annO1 : annO b (1 : Alg) = 0 := by simpa using annO_one (U := Lett) b 1
theorem oo2 : eps (annO b' (annO b (od l * od m))) = b l * b' m - b m * b' l := by
  have h1 (b : Lett →ₗ[ℂ] ℂ) (m) : annO b (od m) = algebraMap ℂ Alg (b m) := by
    simpa [Algebra.algebraMap_eq_smul_one, annO1] using annO_od b m (1 : Alg)
  rw [annO_od, h1, map_add, map_neg, ← Algebra.commutes, ← Algebra.smul_def, map_smul, map_smul, h1, h1]
  simp [Algebra.commutes]; ring
theorem ee2 : eps (annE f' (annE f (ev l * ev m))) = f l * f' m + f m * f' l := by
  have h1 (b : Lett →ₗ[ℂ] ℂ) (m) : annE b (ev m) = algebraMap ℂ Alg (b m) := by
    simpa [Algebra.algebraMap_eq_smul_one, annE1] using annE_ev b m (1 : Alg)
  rw [annE_ev, h1, map_add, ← Algebra.commutes, ← Algebra.smul_def, map_smul, map_smul, h1, h1]
  simp; ring
theorem oe2 : eps (annE f (annO b (od l * ev m))) = b l * f m := by
  have h1 : annE f (ev m) = algebraMap ℂ Alg (f m) := by
    simpa [Algebra.algebraMap_eq_smul_one, annE1] using annE_ev f m (1 : Alg)
  have h2 : annO b (ev m : Alg) = 0 := by simpa [annO1] using annO_ev b m (1 : Alg)
  rw [annO_od, h2, mul_zero, neg_zero, zero_add, map_smul, h1]
  simp

/-- Test of `tw 0 0` with the values at two points. -/
def T00 (x y : Fin 2 ⊕ Fin 2 → ℂ) : Alg →ₗ[ℂ] ℂ := eps.toLinearMap ∘ₗ annO (vl 0 0 y) ∘ₗ annO (vl 0 0 x)
def T03 (x y : Fin 2 ⊕ Fin 2 → ℂ) : Alg →ₗ[ℂ] ℂ := eps.toLinearMap ∘ₗ annE (vl 3 0 y) ∘ₗ annO (vl 0 0 x)
def T33 (x y : Fin 2 ⊕ Fin 2 → ℂ) : Alg →ₗ[ℂ] ℂ := eps.toLinearMap ∘ₗ annE (vl 3 0 y) ∘ₗ annE (vl 3 0 x)

variable (x y : Fin 2 ⊕ Fin 2 → ℂ)
theorem T00_tw : T00 x y (tw 0 0 p q) = MvPolynomial.aeval x p * MvPolynomial.aeval y q - MvPolynomial.aeval x q * MvPolynomial.aeval y p := by
  rw [tw, map_sum, Fin.sum_univ_three]
  refine (congrArg₂ _ (congrArg₂ _ (oo2 _ _ _ _) (oo2 _ _ _ _)) (oo2 _ _ _ _)).trans ?_
  simp [vl]
theorem T03_tw : T03 x y (tw 0 3 p q) = MvPolynomial.aeval x p * MvPolynomial.aeval y q := by
  rw [tw, map_sum, Fin.sum_univ_three]
  refine (congrArg₂ _ (congrArg₂ _ (oe2 _ _ _ _) (oe2 _ _ _ _)) (oe2 _ _ _ _)).trans ?_
  simp [vl]
theorem T33_tw : T33 x y (tw 3 3 p q) = MvPolynomial.aeval x p * MvPolynomial.aeval y q + MvPolynomial.aeval x q * MvPolynomial.aeval y p := by
  rw [tw, map_sum, Fin.sum_univ_three]
  refine (congrArg₂ _ (congrArg₂ _ (ee2 _ _ _ _) (ee2 _ _ _ _)) (ee2 _ _ _ _)).trans ?_
  simp [vl]

/-! ## Types with explicit exponents -/

/-- The type `t` with the exponents `a`, `b` of `μ₀`, `μ₁` and `i`, `j` of `μ̄₀`, `μ̄₁`. -/
abbrev ty (t : Fin 4) (a b i j : ℕ) : Ty := (t, ![a, b], ![i, j])
abbrev mo (a b i j : ℕ) : Spin := μ 0 ^ a * μ 1 ^ b * (μb 0 ^ i * μb 1 ^ j)

theorem two_ty (s a b i j t a' b' i' j') : two (ty s a b i j) (ty t a' b' i' j') = tw s t (mo a b i j) (mo a' b' i' j') := by
  rw [two_eq, pol_eq, pol_eq]
theorem three_ty (s a b i j t a' b' i' j' u a'' b'' i'' j'') : three (ty s a b i j) (ty t a' b' i' j') (ty u a'' b'' i'' j'') =
    th s t u (mo a b i j) (mo a' b' i' j') (mo a'' b'' i'' j'') := by rw [three_eq, pol_eq, pol_eq, pol_eq]
theorem ty_good (t a b i j) : (ty t a b i j).Good ↔ (a + b : ℤ) - (i + j) = ![1, -1, 2, -2] t := Ty.good_iff _
theorem ty_wt (t a b i j) : (ty t a b i j).wt = a + b + (i + j) + 2 := Ty.wt_eq _
theorem ty_lw (t a b i j) : (ty t a b i j).lw = (b : ℤ) - a := rfl
theorem ty_rw (t a b i j) : (ty t a b i j).rw = (j : ℤ) - i := rfl

end Recon.Free.Tab
