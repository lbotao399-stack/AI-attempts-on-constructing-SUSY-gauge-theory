import Recon.Proof.SortTools

/-!
# The average over the signed permutations

The 24 signed permutation matrices of determinant one are products of a diagonal sign matrix and `sgn p · p`. `avD` is the average over the
first, `avP` over the second; both fix the invariants. `avD_word`: a word gets the average of the product of its signs. `avP_word`: the sum
over permutations of colours.
`av_one`, `av_two`, `av_three`: the average of a word with one, two, three letters.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

theorem colour_letter (R : Matrix (Fin 3) (Fin 3) ℝ) (t c a) : colour R (Name.letter (t, c, a)) = ∑ c', (R c' c : ℂ) • Name.letter (t, c', a) := by
  fin_cases t
  exacts [colour_lam R c _, colour_lamb R c _, colour_Ff R c _, colour_Fbar R c _]

/-- The four sign patterns with product one. -/
def sgns : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
def matD (j : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun c => (sgns j c : ℝ)
def matP (p : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ := ((Equiv.Perm.sign p : ℤ) : ℝ) • (p⁻¹).permMatrix ℝ

theorem matD_mem (j) : matD j ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  have a : ∀ j c, sgns j c * sgns j c = 1 := by decide
  have b : ∀ j, sgns j 0 * sgns j 1 * sgns j 2 = 1 := by decide
  constructor
  · rw [matD, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    refine Eq.trans (congrArg diagonal (funext fun c => ?_)) diagonal_one
    simpa using congrArg (Int.cast (R := ℝ)) (a j c)
  · rw [matD, det_diagonal, Fin.prod_univ_three]; exact_mod_cast b j

theorem matP_apply (p) (c c') : matP p c' c = if c' = p c then ((Equiv.Perm.sign p : ℤ) : ℝ) else 0 := by
  have : (c = p⁻¹ c') ↔ c' = p c := by rw [Equiv.Perm.eq_inv_iff_eq, eq_comm]
  simp [matP, PEquiv.toMatrix_apply, eq_comm, this]

theorem sign_sq (p : Equiv.Perm (Fin 3)) : (Equiv.Perm.sign p : ℤ) * Equiv.Perm.sign p = 1 := by
  rw [← Units.val_mul, Int.units_mul_self]; rfl

theorem matP_mem (p) : matP p ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have s : ((Equiv.Perm.sign p : ℤ) : ℝ) * ((Equiv.Perm.sign p : ℤ) : ℝ) = 1 := by exact_mod_cast sign_sq p
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i k
    rw [star_eq_conjTranspose, Matrix.mul_apply, ← Equiv.sum_comp p⁻¹]
    simp [matP_apply, Matrix.one_apply, s, eq_comm]
  · rw [matP, det_smul, det_permutation, Equiv.Perm.sign_inv, Fintype.card_fin]
    linear_combination (((Equiv.Perm.sign p : ℤ) : ℝ) ^ 2 + 1) * s

theorem colour_matD (j t c a) : colour (matD j) (Name.letter (t, c, a)) = (sgns j c : ℂ) • Name.letter (t, c, a) := by
  rw [colour_letter, Finset.sum_eq_single c (fun b _ hb => by rw [matD, diagonal_apply_ne _ hb, Complex.ofReal_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), matD, diagonal_apply_eq, Complex.ofReal_intCast]
theorem colour_matP (p t c a) : colour (matP p) (Name.letter (t, c, a)) = ((Equiv.Perm.sign p : ℤ) : ℂ) • Name.letter (t, p c, a) := by
  rw [colour_letter, Finset.sum_eq_single (p c) (fun b _ hb => by rw [matP_apply, if_neg hb, Complex.ofReal_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), matP_apply, if_pos rfl,
    Complex.ofReal_intCast]

def avD : Alg →ₗ[ℂ] Alg := (1 / 4 : ℂ) • ∑ j, (colour (matD j)).toLinearMap
def avP : Alg →ₗ[ℂ] Alg := (1 / 6 : ℂ) • ∑ p, (colour (matP p)).toLinearMap

theorem inv_fix {x : Alg} (h : x ∈ Inv) {R} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) : colour R x = x :=
  (Submodule.mem_iInf _).1 h ⟨R, hR⟩
theorem avD_inv {x : Alg} (h : x ∈ Inv) : avD x = x := by
  simp only [avD, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply, inv_fix h (matD_mem _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num
theorem avP_inv {x : Alg} (h : x ∈ Inv) : avP x = x := by
  simp only [avP, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply, inv_fix h (matP_mem _), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num [Nat.factorial]
theorem low_inv {N : ℕ} {x : Alg} (h : x ∈ Low N) : x ∈ Inv := by rw [low_eq] at h; exact h.2

/-- A map that fixes `x` replaces the spanning vectors of `x` by their images. -/
theorem fix_mem {ι : Type*} {f : ι → Alg} {S : Set ι} {x : Alg} (h : x ∈ Submodule.span ℂ (f '' S)) {T : Alg →ₗ[ℂ] Alg} (hT : T x = x)
    {M : Submodule ℂ Alg} (hM : ∀ i ∈ S, T (f i) ∈ M) : x ∈ M := by
  rw [← hT]
  refine (Submodule.span_le (p := M.comap T)).2 ?_ h
  rintro _ ⟨i, hi, rfl⟩; exact hM i hi

/-! ## Words -/

/-- The diagonal signs multiply a word with the average of the product of its signs. -/
theorem avD_word (L : List Name) : avD (word L) = ((1 / 4 : ℂ) * ((∑ j, (L.map fun l => sgns j l.2.1).prod : ℤ) : ℂ)) • word L := by
  have (j) : colour (matD j) (word L) = (((L.map fun l => sgns j l.2.1).prod : ℤ) : ℂ) • word L := by
    induction L with
    | nil => simp [word]
    | cons l L ih =>
      simp only [word, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      rw [ih, colour_matD, smul_mul_smul_comm, Int.cast_mul]
  simp only [avD, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply, this, ← Finset.sum_smul, smul_smul, Int.cast_sum]

/-- The colour of a letter is permuted. -/
def pm (p : Equiv.Perm (Fin 3)) (l : Name) : Name := (l.1, p l.2.1, l.2.2)

theorem avP_word (L : List Name) : avP (word L) = (1 / 6 : ℂ) • ∑ p, ((Equiv.Perm.sign p : ℤ) : ℂ) ^ L.length • word (L.map (pm p)) := by
  have (p) : colour (matP p) (word L) = ((Equiv.Perm.sign p : ℤ) : ℂ) ^ L.length • word (L.map (pm p)) := by
    induction L with
    | nil => simp [word]
    | cons l L ih =>
      simp only [word, List.map_cons, List.prod_cons, map_mul, List.length_cons] at ih ⊢
      rw [ih, colour_matP, smul_mul_smul_comm, pow_succ']; rfl
  simp only [avP, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply, this]

theorem sum_perm {A : Type*} [AddCommMonoid A] (F : Equiv.Perm (Fin 3) → A) : ∑ p, F p = F 1 + (F (.swap 0 1) + (F (.swap 0 2) + (F (.swap 1 2) +
    (F (.swap 0 1 * .swap 1 2) + F (.swap 1 2 * .swap 0 1))))) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, .swap 0 1, .swap 0 2, .swap 1 2, .swap 0 1 * .swap 1 2, .swap 1 2 * .swap 0 1} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Each colour is the image of a given one under two permutations. -/
theorem sum_perm_one (f : Fin 3 → Alg) (c : Fin 3) : ∑ p : Equiv.Perm (Fin 3), f (p c) = (2 : ℂ) • ∑ c, f c := by
  rw [sum_perm, Fin.sum_univ_three, two_smul]
  fin_cases c <;> simp [Equiv.swap_apply_def] <;> abel

theorem av_one (l : Name) : avD (word [l]) = 0 := by
  have : ∀ c, ∑ j, sgns j c = 0 := by decide
  rw [avD_word]; simp [this]

/-- `δ_{cd}/3 · two`. -/
theorem av_two (l l' : Name) : avP (avD (word [l, l'])) ∈ Submodule.span ℂ {two (l.1, l.2.2) (l'.1, l'.2.2)} := by
  have a : ∀ c d, c ≠ d → ∑ j, sgns j c * sgns j d = 0 := by decide
  rw [avD_word, map_smul]
  by_cases h : l.2.1 = l'.2.1
  · refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ⟨1 / 3, ?_⟩)
    rw [avP_word]
    have (p : Equiv.Perm (Fin 3)) : ((Equiv.Perm.sign p : ℤ) : ℂ) ^ 2 = 1 := by rw [pow_two]; exact_mod_cast congrArg (Int.cast (R := ℂ)) (sign_sq p)
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, this, one_smul, word, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, pm, ← h]
    rw [sum_perm_one (fun c => Name.letter (l.1, c, l.2.2) * Name.letter (l'.1, c, l'.2.2)), smul_smul]
    norm_num; rfl
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, a _ _ h]
    simp

/-- `ε_{cde}/6 · three`. -/
theorem av_three (l l' m : Name) : avP (avD (word [l, l', m])) ∈ Submodule.span ℂ {three (l.1, l.2.2) (l'.1, l'.2.2) (m.1, m.2.2)} := by
  have a : ∀ c d e, ∑ j, sgns j c * (sgns j d * sgns j e) = 0 ∨ ∃ σ : Equiv.Perm (Fin 3), σ 0 = c ∧ σ 1 = d ∧ σ 2 = e := by decide
  rw [avD_word, map_smul]
  rcases a l.2.1 l'.2.1 m.2.1 with h | ⟨σ, h0, h1, h2⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h]
    simp
  · refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ⟨1 / 6 * ((Equiv.Perm.sign σ : ℤ) : ℂ), ?_⟩)
    have sq (p : Equiv.Perm (Fin 3)) : ((Equiv.Perm.sign p : ℤ) : ℂ) * ((Equiv.Perm.sign p : ℤ) : ℂ) = 1 := by
      exact_mod_cast congrArg (Int.cast (R := ℂ)) (sign_sq p)
    rw [avP_word, ← smul_smul, three, Finset.smul_sum]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun p => ?_)
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, word, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, pm, ← h0, ← h1, ← h2, Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.Perm.inv_apply_self, smul_smul, mul_assoc]
    have : ((Equiv.Perm.sign (p * σ⁻¹) : ℤ) : ℂ) ^ 3 = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign p : ℤ) : ℂ) := by
      rw [pow_succ, pow_two, sq, one_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul, mul_comm]
    rw [this]; rfl

end Recon.Free
