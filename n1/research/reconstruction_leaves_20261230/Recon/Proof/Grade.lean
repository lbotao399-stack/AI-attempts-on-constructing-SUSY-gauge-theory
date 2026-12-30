import Recon.Proof.WordTools

/-! # Node `Grade`: what the maps of the free multiplet do with the dimension -/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

variable {S : Set ℕ}

theorem rot_wd (g) {x : Alg} (hx : x ∈ Wd S) : rotA g x ∈ Wd S := by
  refine wd_hom (fun l hl => letter_ind (C := fun k x => rotA g x ∈ Wd {k}) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_)
    (fun c n p hp => ?_) hl) hx <;> beta_reduce
  · rw [rotA_lam]; exact lam_mem c (bi_rS g hp) rfl (by simp; ring)
  · rw [rotA_lamb]; exact lamb_mem c (bi_rS g hp) rfl (by simp; ring)
  · rw [rotA_Ff]; exact Ff_mem c (bi_rS g hp) rfl (by simp; ring)
  · rw [rotA_Fbar]; exact Fbar_mem c (bi_rS g hp) rfl (by simp; ring)

theorem red_wd {x : Alg} (hx : x ∈ Wd S) : red x ∈ Wd S := by
  refine wd_hom (fun l hl => letter_ind (C := fun k x => red x ∈ Wd {k}) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_)
    (fun c n p hp => ?_) hl) hx <;> beta_reduce
  · rw [red_lam]; exact lam_mem c (bi_r0 hp) rfl (by simp; ring)
  · rw [red_lamb]; exact zero_mem _
  · rw [red_Ff]; exact zero_mem _
  · rw [red_Fbar]; exact Fbar_mem c (bi_r0 hp) rfl (by simp; ring)

theorem Qb_wd (α) {x : Alg} (hx : x ∈ Wd S) : Qb α x ∈ Wd {k | 3 ≤ k ∧ ∃ j ∈ S, k = j + 1} := by
  refine wd_der (m := 0) (n := 1) (isDer_Qb α) (fun l hl => letter_ind (C := fun w x => Qb α x ∈ Wd {k | 3 ≤ k ∧ k + 0 = w + 1})
    (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) hl) hx <;> beta_reduce
  · rw [Qb_lam]; exact zero_mem _
  · rw [Qb_lamb]; exact Fbar_mem c (bi_mul (bi_μb α) hp) (by omega) ⟨by omega, by omega⟩
  · rw [Qb_Ff]; exact lam_mem c (bi_mul (bi_μb α) hp) (by omega) ⟨by omega, by omega⟩
  · rw [Qb_Fbar]; exact zero_mem _

theorem Q_wd (α) {x : Alg} (hx : x ∈ Wd S) : Q α x ∈ Wd {k | 3 ≤ k ∧ ∃ j ∈ S, k = j + 1} := by
  refine wd_der (m := 0) (n := 1) (isDer_Q α) (fun l hl => letter_ind (C := fun w x => Q α x ∈ Wd {k | 3 ≤ k ∧ k + 0 = w + 1})
    (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) hl) hx <;> beta_reduce
  · rw [Q_lam]; exact Ff_mem c (bi_mul (bi_μ α) hp) (by omega) ⟨by omega, by omega⟩
  · rw [Q_lamb]; exact zero_mem _
  · rw [Q_Ff]; exact zero_mem _
  · rw [Q_Fbar]; exact lamb_mem c (bi_mul (bi_μ α) hp) (by omega) ⟨by omega, by omega⟩

theorem hom_wd {x : Alg} (hx : x ∈ Wd S) : hom x ∈ Wd {k | 3 ≤ k ∧ k + 1 ∈ S} := by
  refine Wd_mono ?_ (wd_der (S := S) (m := 1) (n := 0) isDer_hom (fun l hl => letter_ind (C := fun w x => hom x ∈ Wd {k | 3 ≤ k ∧ k + 1 = w + 0})
    (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) hl) hx)
  · rintro k ⟨h, j, hj, e⟩; exact ⟨h, by rw [e]; exact hj⟩
  all_goals beta_reduce
  · rw [hom_lam]
    rcases n with _ | n
    · rw [bi_div_zero hp, Ff_zero]; exact zero_mem _
    · exact Ff_mem c (bi_div hp) (by omega) ⟨by omega, by omega⟩
  · rw [hom_lamb]; exact zero_mem _
  · rw [hom_Ff]; exact zero_mem _
  · rw [hom_Fbar]; exact lamb_mem c (bi_div hp) (by omega) ⟨by omega, by omega⟩

/-! ## The flow on the cohomology -/

/-- The good letters `λ`, `F̄` without `μ̄_-`. -/
def Coh (l : Name) : Prop := l.Good ∧ (l.1 = 0 ∨ l.1 = 3) ∧ l.2.2.2 0 = 0

theorem r0_poly (l : Name) : r0 l.poly = if l.2.2.2 0 = 0 then l.poly else 0 := by
  rw [poly_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, r0_μ, r0_μ, r0_μb0, r0_μb1]
  split_ifs with h <;> simp [h]

theorem red_letter (l : Name) (hl : l.Good) : (Coh l ∧ red l.letter = l.letter) ∨ red l.letter = 0 := by
  obtain ⟨t, c, a⟩ := l
  by_cases h : a.2 0 = 0
  · fin_cases t
    · refine .inl ⟨⟨hl, .inl rfl, h⟩, ?_⟩
      change red (lam c (Name.poly (0, c, a))) = lam c (Name.poly (0, c, a))
      rw [red_lam, r0_poly, if_pos h]
    · exact .inr (red_lamb _ _)
    · exact .inr (red_Ff _ _)
    · refine .inl ⟨⟨hl, .inr rfl, h⟩, ?_⟩
      change red (Fbar c (Name.poly (3, c, a))) = Fbar c (Name.poly (3, c, a))
      rw [red_Fbar, r0_poly, if_pos h]
  · right
    fin_cases t
    · change red (lam c (Name.poly (0, c, a))) = 0
      rw [red_lam, r0_poly, if_neg h, lam_zero]
    · exact red_lamb _ _
    · exact red_Ff _ _
    · change red (Fbar c (Name.poly (3, c, a))) = 0
      rw [red_Fbar, r0_poly, if_neg h, Fbar_zero]

theorem red_word (L : List Name) (hL : ∀ l ∈ L, l.Good) : ((∀ l ∈ L, Coh l) ∧ red (word L) = word L) ∨ red (word L) = 0 := by
  induction L with
  | nil => exact .inl ⟨by simp, map_one _⟩
  | cons l L ih =>
    rw [word_cons, map_mul]
    rcases red_letter l (hL l (by simp)) with ⟨h, e⟩ | e
    · rcases ih fun l hl => hL l (by simp [hl]) with ⟨h', e'⟩ | e'
      · exact .inl ⟨List.forall_mem_cons.2 ⟨h, h'⟩, by rw [e, e']⟩
      · exact .inr (by rw [e', mul_zero])
    · exact .inr (by rw [e, zero_mul])

/-- The values of `red` are combinations of words in the letters `Coh`. -/
theorem red_coh {x : Alg} (hx : x ∈ Wd S) : red x ∈ Submodule.span ℂ (word '' {L | (∀ l ∈ L, Coh l) ∧ wt L ∈ S}) :=
  wd_le (P := (Submodule.span ℂ (word '' {L | (∀ l ∈ L, Coh l) ∧ wt L ∈ S})).comap red.toLinearMap) (fun L hL hw => by
    change red (word L) ∈ Submodule.span ℂ (word '' {L | (∀ l ∈ L, Coh l) ∧ wt L ∈ S})
    rcases red_word L hL with ⟨h, e⟩ | e
    · rw [e]; exact Submodule.subset_span ⟨L, ⟨h, hw⟩, rfl⟩
    · rw [e]; exact zero_mem _) hx

theorem vfS_monomial (p q : ℕ) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) (r : ℂ) : vfS p q (MvPolynomial.monomial m r) =
    (r * (((m (.inl 0)).descFactorial p * (m (.inl 1) + 1).descFactorial q : ℂ) - (m (.inl 0) + 1).descFactorial p * (m (.inl 1)).descFactorial q)) •
      (μ 0 ^ (m (.inl 0) + 1 - p) * μ 1 ^ (m (.inl 1) + 1 - q) * μb 0 ^ m (.inr 0) * μb 1 ^ (m (.inr 1) + 2 - p - q)) := by
  have e : (MvPolynomial.monomial m r : Spin) = r • MvPolynomial.basisMonomials (Fin 2 ⊕ Fin 2) ℂ m := by simp [MvPolynomial.smul_monomial]
  rw [e, map_smul, vfS, Basis.constr_basis, smul_smul]

/-- On polynomials without `μ̄_-` no exponent of `vfS` is cut off. -/
theorem vfS_poly (p q : ℕ) (l : Name) (h : l.2.2.2 0 = 0) (hb : l.2.2.1 0 + l.2.2.1 1 ≤ l.2.2.2 1 + 1) :
    vfS p q l.poly = 0 ∨ ∃ a b, a + (p + q) = l.2.2.1 0 + l.2.2.1 1 + 2 ∧ b + (p + q) = l.2.2.2 1 + 2 ∧ vfS p q l.poly ∈ Bi a b := by
  obtain ⟨t, c, i, j⟩ := l
  dsimp only at h hb ⊢
  let m : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim i j)
  have e : Name.poly (t, c, i, j) = MvPolynomial.monomial m 1 := by rw [poly_eq, monomial_eq', map_one, one_mul]; rfl
  rw [e, vfS_monomial, one_mul]
  change (((i 0).descFactorial p * (i 1 + 1).descFactorial q : ℂ) - (i 0 + 1).descFactorial p * (i 1).descFactorial q) •
    (μ 0 ^ (i 0 + 1 - p) * μ 1 ^ (i 1 + 1 - q) * μb 0 ^ j 0 * μb 1 ^ (j 1 + 2 - p - q)) = 0 ∨ ∃ a b, _ ∧ _ ∧
    (((i 0).descFactorial p * (i 1 + 1).descFactorial q : ℂ) - (i 0 + 1).descFactorial p * (i 1).descFactorial q) •
    (μ 0 ^ (i 0 + 1 - p) * μ 1 ^ (i 1 + 1 - q) * μb 0 ^ j 0 * μb 1 ^ (j 1 + 2 - p - q)) ∈ Bi a b
  by_cases hc : p ≤ i 0 + 1 ∧ q ≤ i 1 + 1 ∧ p + q ≤ i 0 + i 1 + 1
  · obtain ⟨h₁, h₂, h₃⟩ := hc
    refine .inr ⟨i 0 + 1 - p + (i 1 + 1 - q), j 1 + 2 - p - q, by omega, by omega, Submodule.smul_mem _ _ ?_⟩
    rw [h, pow_zero, mul_one]
    exact bi_cast (bi_mul (bi_mul (bi_pow (bi_μ 0) _) (bi_pow (bi_μ 1) _)) (bi_pow (bi_μb 1) _)) (by simp) (by simp)
  · have h₁ : (i 0).descFactorial p * (i 1 + 1).descFactorial q = 0 := by
      rw [Nat.mul_eq_zero, Nat.descFactorial_eq_zero_iff_lt, Nat.descFactorial_eq_zero_iff_lt]; omega
    have h₂ : (i 0 + 1).descFactorial p * (i 1).descFactorial q = 0 := by
      rw [Nat.mul_eq_zero, Nat.descFactorial_eq_zero_iff_lt, Nat.descFactorial_eq_zero_iff_lt]; omega
    left
    rw [show ((i 0).descFactorial p * (i 1 + 1).descFactorial q : ℂ) = 0 by exact_mod_cast h₁,
      show ((i 0 + 1).descFactorial p * (i 1).descFactorial q : ℂ) = 0 by exact_mod_cast h₂, sub_zero, zero_smul]

theorem vf_letter (p q : ℕ) (l : Name) (hl : Coh l) : vf p q l.letter ∈ Wd {k | 3 ≤ k ∧ k + 2 * (p + q) = l.wt + 4} := by
  obtain ⟨g, ht, h⟩ := hl
  obtain ⟨t, c, i, j⟩ := l
  dsimp only at ht h
  have w : Name.wt (t, c, i, j) = i 0 + i 1 + j 1 + 2 := by simp [Name.wt, Fin.sum_univ_two, h]
  rw [w]
  rcases ht with rfl | rfl
  · have g : ((i 0 : ℤ) + i 1) - j 1 = 1 := by simpa [Name.Good, Fin.sum_univ_two, h] using g
    change vf p q (lam c (Name.poly (0, c, i, j))) ∈ _
    rw [vf_lam]
    rcases vfS_poly p q (0, c, i, j) h (by dsimp only; omega) with e | ⟨a, b, e, e', hv⟩
    · rw [e, lam_zero]; exact zero_mem _
    · dsimp only at e e'; exact lam_mem c hv (by omega) ⟨by omega, by omega⟩
  · have g : ((i 0 : ℤ) + i 1) - j 1 = -2 := by simpa [Name.Good, Fin.sum_univ_two, h] using g
    change vf p q (Fbar c (Name.poly (3, c, i, j))) ∈ _
    rw [vf_Fbar]
    rcases vfS_poly p q (3, c, i, j) h (by dsimp only; omega) with e | ⟨a, b, e, e', hv⟩
    · rw [e, Fbar_zero]; exact zero_mem _
    · dsimp only at e e'; exact Fbar_mem c hv (by omega) ⟨by omega, by omega⟩

theorem vf_wd (p q : ℕ) {x : Alg} (hx : x ∈ Wd S) (h : red x = x) : vf p q x ∈ Wd {k | 3 ≤ k ∧ ∃ j ∈ S, k + 2 * (p + q) = j + 4} := by
  have hc := red_coh hx
  rw [h] at hc
  refine (Submodule.span_le (p := (Wd {k | 3 ≤ k ∧ ∃ j ∈ S, k + 2 * (p + q) = j + 4}).comap (vf p q))).2 ?_ hc
  rintro _ ⟨L, ⟨hL, hw⟩, rfl⟩
  exact Wd_mono (S := {k | 3 ≤ k ∧ k + 2 * (p + q) = wt L + 4}) (S' := {k | 3 ≤ k ∧ ∃ j ∈ S, k + 2 * (p + q) = j + 4})
    (fun _ hk => ⟨hk.1, _, hw, hk.2⟩) (der_word (isDer_vf p q) (P := Coh) (fun _ h => h.1) (vf_letter p q) L hL)

theorem C0_wd : C0 ∈ Wd {9} := by
  have h (α β : Fin 2) (c) : lam c (μ α) * Fbar c (μ β * μb 1 ^ 3) ∈ Wd {9} :=
    mul_mem (S := {3}) (S' := {6}) (by rintro _ rfl _ rfl; rfl) (lam_mem c (bi_μ α) rfl rfl)
      (Fbar_mem c (bi_mul (bi_μ β) (bi_pow (bi_μb 1) 3)) rfl rfl)
  exact Submodule.sum_mem _ fun c _ => sub_mem (h 0 1 c) (h 1 0 c)
theorem chi_wd : chi ∈ Wd {7} := Submodule.sum_mem _ fun c _ =>
  mul_mem (S := {3}) (S' := {4}) (by rintro _ rfl _ rfl; rfl) (lamb_mem c (bi_μb 1) rfl rfl) (Fbar_mem c (bi_pow (bi_μb 1) 2) rfl rfl)

theorem grade : Grade where
  rot g _ _ hx := rot_wd g hx
  red _ _ hx := red_wd hx
  Qb α _ _ hx := Qb_wd α hx
  Q α _ _ hx := Q_wd α hx
  hom _ _ hx := hom_wd hx
  vf p q _ _ hx h := vf_wd p q hx h
  C0 := C0_wd
  chi := chi_wd

example : Grade := grade

end Recon.Free
#print axioms Recon.Free.grade
