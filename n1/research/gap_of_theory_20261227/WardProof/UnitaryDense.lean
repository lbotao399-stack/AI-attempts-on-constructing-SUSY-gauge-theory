import WardDag.UnitaryDense

noncomputable section
open scoped ComplexConjugate
open Complex Matrix
namespace GoT.WardProof.UnitaryDense
open GoT _root_.MvPolynomial

/-- A polynomial in three variables that vanishes on `ℝ³` is zero. -/
theorem real_zero : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℂ),
    (∀ u : Fin n → ℝ, q.eval (fun i => (u i : ℂ)) = 0) → q = 0 := by
  intro n
  induction n with
  | zero =>
    intro q h
    obtain ⟨c, rfl⟩ := C_surjective (Fin 0) q
    simpa using h 0
  | succ n ih =>
    intro q h
    refine (map_eq_zero_iff _ (finSuccEquiv ℂ n).injective).mp ?_
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_zero]
    refine ih _ fun u => ?_
    have z : (finSuccEquiv ℂ n q).map (eval fun i => (u i : ℂ)) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective ofReal_injective).mono ?_)
      rintro _ ⟨x, rfl⟩
      have := h (Fin.cons x u)
      rw [Set.mem_setOf_eq, Polynomial.IsRoot, ← eval_eq_eval_mv_eval', ← this]
      congr 2
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [← Polynomial.coeff_map, z, Polynomial.coeff_zero]

/-- The numerator and the denominator of the Cayley transform. -/
def nm {R : Type} [CommRing R] (i : R) (u : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - 2 * i * u 2, -(2 * i * u 0) - 2 * u 1;
     -(2 * i * u 0) + 2 * u 1, 1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) + 2 * i * u 2]
def dn {R : Type} [CommRing R] (u : Fin 3 → R) : R := 1 + (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)

theorem nm_eval (u : Fin 3 → ℂ) (a b) : eval u (nm (C I) X a b) = nm I u a b := by
  fin_cases a <;> fin_cases b <;> simp [nm]
theorem dn_eval (u : Fin 3 → ℂ) : eval u (dn X) = dn u := by simp [dn]

/-- The entries of a pair in which the factor `b` is the matrix `A`. -/
def ent (b : Bool) (A c : Fin 2 → Fin 2 → ℂ) (i : Bool × Fin 2 × Fin 2) : ℂ :=
  if i.1 = b then A i.2.1 i.2.2 else c i.2.1 i.2.2

theorem hom (b : Bool) (c : Fin 2 → Fin 2 → ℂ) (p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ) :
    ∃ (q : MvPolynomial (Fin 3) ℂ) (d : ℕ), ∀ u, dn u ≠ 0 →
      q.eval u = dn u ^ d * p.eval (ent b (fun i j => nm I u i j / dn u) c) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun u _ => by simp⟩
  | add p r hp hr =>
    obtain ⟨q, d, h⟩ := hp
    obtain ⟨q', d', h'⟩ := hr
    refine ⟨q * dn X ^ d' + q' * dn X ^ d, d + d', fun u hu => ?_⟩
    simp only [map_add, map_mul, map_pow, dn_eval, h u hu, h' u hu]
    ring
  | mul_X p i hp =>
    obtain ⟨q, d, h⟩ := hp
    refine ⟨q * (if i.1 = b then nm (C I) X i.2.1 i.2.2 else C (c i.2.1 i.2.2) * dn X), d + 1, fun u hu => ?_⟩
    simp only [map_mul, h u hu, eval_X, ent]
    split_ifs
    · rw [nm_eval]; field_simp; ring
    · rw [map_mul, dn_eval, eval_C]; ring

theorem unit_mat (u : Fin 3 → ℝ) : ∃ A : SL2, A.1 ∈ unitary M2 ∧
    A.1 = Matrix.of fun i j => nm I (fun k => (u k : ℂ)) i j / dn fun k => (u k : ℂ) := by
  have r : dn (fun k => (u k : ℂ)) = ((dn u : ℝ) : ℂ) := by simp [dn]
  have r0 : (dn u : ℝ) ≠ 0 := by unfold dn; positivity
  have r1 : ((dn u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r0
  have key : ((1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) : ℝ) : ℂ) ^ 2 + 4 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) = ((dn u : ℝ) : ℂ) ^ 2 := by
    simp only [dn]; push_cast; ring
  push_cast at key
  have I2 := I_sq
  have un0 : ∀ i j, ∑ k, conj (nm I (fun k => (u k : ℂ)) k i) * nm I (fun k => (u k : ℂ)) k j =
      if i = j then ((dn u : ℝ) : ℂ) ^ 2 else 0 := by
    intro i j
    have c2 : conj (2:ℂ) = 2 := map_ofNat _ 2
    fin_cases i <;> fin_cases j <;> simp [nm, Fin.sum_univ_two, c2]
    · linear_combination key - (4 * ((u 0:ℂ) ^ 2 + u 2 ^ 2)) * I2
    · ring
    · ring
    · linear_combination key - (4 * ((u 0:ℂ) ^ 2 + u 2 ^ 2)) * I2
  have un : star (Matrix.of fun i j => nm I (fun k => (u k : ℂ)) i j / dn fun k => (u k : ℂ)) *
      (Matrix.of fun i j => nm I (fun k => (u k : ℂ)) i j / dn fun k => (u k : ℂ)) = (1 : M2) := by
    rw [r]
    ext i j
    have k := un0 i j
    rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_def, map_div₀, conj_ofReal]
    have e : ∀ x, conj (nm I (fun k => (u k : ℂ)) x i) / ((dn u : ℝ) : ℂ) * (nm I (fun k => (u k : ℂ)) x j / ((dn u : ℝ) : ℂ)) =
        (conj (nm I (fun k => (u k : ℂ)) x i) * nm I (fun k => (u k : ℂ)) x j) / ((dn u : ℝ) : ℂ) ^ 2 := fun x => by
      rw [div_mul_div_comm, sq]
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_div, k]
    split_ifs
    · exact div_self (pow_ne_zero 2 r1)
    · exact zero_div _
  refine ⟨⟨Matrix.of fun i j => nm I (fun k => (u k : ℂ)) i j / dn fun k => (u k : ℂ), ?_⟩, ?_, rfl⟩
  · rw [Matrix.det_fin_two, r]
    simp only [Matrix.of_apply, nm, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.head_fin_const]
    field_simp
    linear_combination key + (4 * ((u 0:ℂ) ^ 2 + u 2 ^ 2) * -1) * I2
  · exact unitary.mem_iff.mpr ⟨un, mul_eq_one_comm.mp un⟩

theorem one_near (b : Bool) (c : Fin 2 → Fin 2 → ℂ) (p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ)
    (h : ∀ A : SL2, A.1 ∈ unitary M2 → p.eval (ent b A.1 c) = 0) (A : SL2) (hA : A.1 0 0 + A.1 1 1 + 2 ≠ 0) :
    p.eval (ent b A.1 c) = 0 := by
  obtain ⟨q, d, hq⟩ := hom b c p
  have z : q = 0 := real_zero q fun u => by
    obtain ⟨B, hB, e⟩ := unit_mat u
    have r0 : dn (fun k => (u k : ℂ)) ≠ 0 := by
      have : (dn u : ℝ) ≠ 0 := by unfold dn; positivity
      have e : dn (fun k => (u k : ℂ)) = ((dn u : ℝ) : ℂ) := by simp [dn]
      rw [e]; exact_mod_cast this
    rw [hq _ r0]
    have := h B hB
    rw [e] at this
    exact mul_eq_zero_of_right _ this
  have dt := A.2
  rw [Matrix.det_fin_two] at dt
  let u : Fin 3 → ℂ := ![I * (A.1 0 1 + A.1 1 0) / (A.1 0 0 + A.1 1 1 + 2),
    (A.1 1 0 - A.1 0 1) / (A.1 0 0 + A.1 1 1 + 2), I * (A.1 0 0 - A.1 1 1) / (A.1 0 0 + A.1 1 1 + 2)]
  have I2 := I_sq
  have du : dn u = 4 / (A.1 0 0 + A.1 1 1 + 2) := by
    simp only [dn, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    field_simp
    linear_combination ((A.1 0 1 + A.1 1 0) ^ 2 + (A.1 0 0 - A.1 1 1) ^ 2) * (A.1 0 0 + A.1 1 1 + 2) * I2
      + 4 * (A.1 0 0 + A.1 1 1 + 2) * dt
  have d0 : dn u ≠ 0 := by rw [du]; exact div_ne_zero (by norm_num) hA
  have nu (i j) : nm I u i j / dn u = A.1 i j := by
    rw [div_eq_iff d0]
    have k : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = dn u - 1 := by rw [dn]; ring
    fin_cases i <;> fin_cases j <;> simp only [nm, k, du] <;> simp [u] <;> field_simp <;> ring_nf <;> simp only [I_sq] <;> ring
  have := hq u d0
  simp only [nu, z, map_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ d0)

theorem one (b : Bool) (c : Fin 2 → Fin 2 → ℂ) (p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ)
    (h : ∀ A : SL2, A.1 ∈ unitary M2 → p.eval (ent b A.1 c) = 0) (A : SL2) : p.eval (ent b A.1 c) = 0 := by
  by_cases hA : A.1 0 0 + A.1 1 1 + 2 = 0
  · let p' := bind₁ (fun i : Bool × Fin 2 × Fin 2 => if i.1 = b then -X i else X i) p
    have e (B : SL2) : p'.eval (ent b B.1 c) = p.eval (ent b (-B).1 c) := by
      simp only [p', eval, eval₂Hom_bind₁]
      congr 2
      funext i
      by_cases k : i.1 = b <;> simp [k, ent, SpecialLinearGroup.coe_neg]
    have := one_near b c p' (fun B hB => by
      rw [e]
      refine h _ ?_
      rw [SpecialLinearGroup.coe_neg]
      rw [unitary.mem_iff] at hB ⊢
      simpa using hB) (-A) (by
        rw [SpecialLinearGroup.coe_neg, Matrix.neg_apply, Matrix.neg_apply]
        intro k
        have : (4 : ℂ) = 0 := by linear_combination hA + k
        norm_num at this)
    rwa [e, neg_neg] at this
  · exact one_near b c p h A hA

end GoT.WardProof.UnitaryDense

namespace GoT
open WardProof.UnitaryDense in
theorem WardProof.UnitaryDense : Ward.UnitaryDense := fun p h => by
  have et (A B : SL2) : entries A B = ent true A.1 B.1 := by
    funext ⟨i, j⟩; cases i <;> simp [entries, ent]
  have ef (A B : SL2) : entries A B = ent false B.1 A.1 := by
    funext ⟨i, j⟩; cases i <;> simp [entries, ent]
  intro A B
  rw [ef]
  refine one false A.1 p (fun B hB => ?_) B
  rw [← ef, et]
  refine one true B.1 p (fun A hA => ?_) A
  rw [← et]
  exact h A B hA hB
end GoT
