import LatticeGap.Checks.Expect
import LatticeMove.Substitution

/-!
# Complex conjugation and the opposite order in the Berezin integral

The number of slots is divisible by four. So the reversed word has the integral of the original word with the opposite
matrix, and an antilinear substitution in the opposite order gives the complex conjugate, up to one Jacobian.
-/

open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Exchange
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LatticeMove

theorem orderedWord_star {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ) :
    star (orderedWord N k A f) = orderedWord N k (A.map star) fun j i => star (f j i) := by
  unfold orderedWord
  by_cases hN : N = 0
  · by_cases hk : k = 0 <;> simp [hN, hk]
  by_cases h : k ≤ N ∧ (N - k) % 2 = 0
  · simp only [hN, h, dif_neg, not_false_eq_true, and_self, if_true, star_div₀, star_sum, star_mul', star_prod, star_pow,
      Matrix.map_apply]
    simp
  · simp [hN, h]

theorem orderedWord_neg {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ) :
    orderedWord N k (-A) f = (-1) ^ ((N - k) / 2) * orderedWord N k A f := by
  unfold orderedWord
  by_cases hN : N = 0
  · subst hN; simp
  by_cases h : k ≤ N ∧ (N - k) % 2 = 0
  · simp only [hN, h, dif_neg, not_false_eq_true, and_self, if_true]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Matrix.neg_apply, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    ring
  · simp [hN, h]

theorem sign_rev (k : ℕ) : Equiv.Perm.sign (Fin.revPerm (n := k)) = (-1) ^ (k * (k - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have h : ∀ j : Fin k, ∏ i ∈ Finset.Iio j, (if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) = (-1) ^ j.val := by
    intro j
    rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℤˣ)) fun i hi => ?_]
    · simp
    · have := Finset.mem_Iio.1 hi
      rw [if_neg]
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
      exact this.not_lt
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i),
    Finset.sum_range_id]

/-- The word in the opposite order. -/
theorem orderedWord_rev {N k : ℕ} (hN : N % 4 = 0) (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ) :
    orderedWord N k A (fun j => f j.rev) = orderedWord N k (-A) f := by
  have h := orderedWord_perm A f Fin.revPerm
  simp only [Fin.revPerm_apply] at h
  rw [h, orderedWord_neg, sign_rev]
  by_cases hk : k ≤ N ∧ (N - k) % 2 = 0
  · congr 1
    obtain ⟨p, hp⟩ : ∃ p, k = 2 * p := ⟨k / 2, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, N = 4 * q := ⟨N / 4, by omega⟩
    subst hp hq
    have e1 : 2 * p * (2 * p - 1) / 2 = p * (2 * p - 1) := by rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    have e2 : (4 * q - 2 * p) / 2 = 2 * q - p := by omega
    rw [e1, e2]
    push_cast
    have s1 : ((-1 : ℂ)) ^ (p * (2 * p - 1)) = (-1) ^ p := by
      rcases Nat.eq_zero_or_pos p with h0 | h0
      · subst h0; simp
      · rw [mul_comm, pow_mul, Odd.neg_one_pow ⟨p - 1, by omega⟩]
    have s2 : ((-1 : ℂ)) ^ (2 * q - p) = (-1) ^ p := by
      have : p ≤ 2 * q := by omega
      have h3 : ((-1 : ℂ)) ^ (2 * q - p) * (-1) ^ p = 1 := by rw [← pow_add, Nat.sub_add_cancel this, pow_mul]; simp
      have h4 : ((-1 : ℂ)) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; simp
      exact mul_right_cancel₀ (pow_ne_zero p (by norm_num : (-1 : ℂ) ≠ 0)) (h3.trans h4.symm)
    rw [s1, s2]
  · have z : orderedWord N k A f = 0 := by
      unfold orderedWord
      by_cases h0 : N = 0
      · have : k ≠ 0 := by omega
        simp [h0, this]
      · simp [h0, hk]
    rw [z, mul_zero, mul_zero]

variable {n : ℕ} [NeZero n]

/-- The antilinear map that reverses products and sends each slot to a row of `T`. -/
def mir (T : Op n) : Obs n →ₛₗ[starRingEnd ℂ] Obs n where
  toFun P := (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).sum fun l z => star z • (l.toList.reverse.map fun i => row (T i)).prod
  map_add' P Q := by
    rw [map_add]
    exact Finsupp.sum_add_index' (by simp) fun l y z => by rw [star_add, add_smul]
  map_smul' c P := by
    rw [map_smul]
    refine (Finsupp.sum_smul_index (by simp)).trans ?_
    rw [Finsupp.smul_sum]
    exact Finsupp.sum_congr fun l _ => by rw [star_mul', mul_smul]; rfl

theorem equiv_mon (l : List (Slot n)) : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) (mon l) =
    Finsupp.single (FreeMonoid.ofList l) (1 : ℂ) := by
  induction l with
  | nil => rw [mon_nil, map_one]; rfl
  | cons i l ih =>
    rw [mon_cons, map_mul, ih]
    have : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) (FreeAlgebra.ι ℂ i) =
        MonoidAlgebra.single (FreeMonoid.of i) (1 : ℂ) := by
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
    rw [this]
    erw [MonoidAlgebra.single_mul_single]
    rw [one_mul]; rfl

theorem mir_mon (T : Op n) (l : List (Slot n)) : mir T (mon l) = (l.reverse.map fun i => row (T i)).prod := by
  have h : Finsupp.sum (Finsupp.single (FreeMonoid.ofList l) (1 : ℂ))
      (fun l z => star z • (l.toList.reverse.map fun i => row (T i)).prod) = (l.reverse.map fun i => row (T i)).prod := by
    rw [Finsupp.sum_single_index (by rw [star_zero, zero_smul]), star_one, one_smul]; rfl
  rw [← h, ← equiv_mon]; rfl

theorem mir_ι (T : Op n) (i : Slot n) : mir T (FreeAlgebra.ι ℂ i) = row (T i) := by
  have : FreeAlgebra.ι ℂ i = mon [i] := by simp [mon]
  rw [this, mir_mon]; simp

theorem mir_one (T : Op n) : mir T 1 = 1 := by rw [← mon_nil, mir_mon]; rfl

theorem mir_scalar (T : Op n) (c : ℂ) : mir T (algebraMap ℂ (Obs n) c) = algebraMap ℂ (Obs n) (star c) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, mir_one, Algebra.algebraMap_eq_smul_one]; rfl

theorem mir_mul (T : Op n) (P Q : Obs n) : mir T (P * Q) = mir T Q * mir T P := by
  induction mem_mon P using Submodule.span_induction with
  | zero => simp
  | add x y _ _ h h' => rw [add_mul, map_add, h, h', map_add, mul_add]
  | smul c x _ h => rw [smul_mul_assoc, map_smulₛₗ, h, map_smulₛₗ, mul_smul_comm]
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    induction mem_mon Q using Submodule.span_induction with
    | zero => simp
    | add x y _ _ h h' => rw [mul_add, map_add, h, h', map_add, add_mul]
    | smul c x _ h => rw [mul_smul_comm, map_smulₛₗ, h, map_smulₛₗ, smul_mul_assoc]
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [← mon_append, mir_mon, mir_mon, mir_mon, List.reverse_append, List.map_append, List.prod_append]

theorem mir_prod (T : Op n) (l : List (Obs n)) : mir T l.prod = (l.reverse.map (mir T)).prod := by
  induction l with
  | nil => simp [mir_one]
  | cons a l ih => rw [List.prod_cons, mir_mul, ih, List.reverse_cons, List.map_append, List.prod_append]; simp

theorem mir_row (T : Op n) (f : Slot n → ℂ) : mir T (row f) = row fun j => ∑ i, star (f i) * T i j := by
  simp only [row, map_sum, map_smulₛₗ, mir_ι, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  rfl

/-- The integral of a product of rows, for any matrix that comes from a configuration. -/
theorem berezin_list (U : Config n) (m : ℝ) (l : List (Slot n)) (g : Slot n → Slot n → ℂ) :
    berezin U m (l.reverse.map fun i => row (g i)).prod = fieldWord U m l.length fun j => g (l.get j.rev) := by
  have : (l.reverse.map fun i => row (g i)) = List.ofFn fun j : Fin l.length => row (g (l.get j.rev)) := by
    refine List.ext_getElem (by simp) fun a h h' => ?_
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.get_eq_getElem, Fin.val_rev]
    have e : l.length - 1 - a = l.length - (a + 1) := by omega
    simp only [e]
  rw [this, berezin_rows]

/-- **Reflection of the Berezin integral.** -/
theorem berezin_mir (T : Op n) {U U' : Config n} {m : ℝ}
    (h : majoranaMatrix U' m = -(Tᵀ * (majoranaMatrix U m).map star * T)) (x : Obs n) :
    berezin U' m (mir T x) = (orderedMatrix T).det * star (berezin U m x) := by
  induction mem_mon x using Submodule.span_induction with
  | zero => simp
  | add x y _ _ h h' => rw [map_add, map_add, map_add, h, h', star_add, mul_add]
  | smul c x _ h => rw [map_smulₛₗ, map_smul, map_smul, h]; simp only [smul_eq_mul, star_mul', starRingEnd_apply]; ring
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h4 : slotCount n % 4 = 0 := by rw [slotCount_eq]; omega
    rw [mir_mon, berezin_list, berezin_mon]
    unfold fieldWord
    have e : orderedMatrix (majoranaMatrix U' m) =
        -((orderedMatrix T)ᵀ * (orderedMatrix (majoranaMatrix U m)).map star * orderedMatrix T) := by
      rw [h, ← show orderedMatrix ((majoranaMatrix U m).map star) = (orderedMatrix (majoranaMatrix U m)).map star from rfl,
        ← ordered_congr]; rfl
    rw [e, orderedWord_rev h4 _ fun (j : Fin l.length) i => T (l.get j) ((slotOrder n).symm i), neg_neg, orderedWord_star,
      ← orderedWord_congr]
    congr 1
    funext j i
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (slotOrder n (l.get j))]
    · simp [orderedMatrix]
    · intro b _ hb
      beta_reduce
      rw [if_neg, star_zero, zero_mul]
      intro q; exact hb (by rw [← q, Equiv.apply_symm_apply])
    · simp

end LatticeMove
