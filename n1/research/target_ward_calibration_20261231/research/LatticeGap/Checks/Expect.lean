import LatticeGap.Limit

/-! The expectation of a product of linear fields is the U01 expectation. -/

noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01

namespace LatticeGap

variable {n : ℕ} [NeZero n]

theorem slotCount_ne_zero : slotCount n ≠ 0 := by
  have := NeZero.ne n
  simp [slotCount, this]

/-- The word of U01 is multilinear in its rows. -/
theorem fieldWord_expand (U : Config n) (m : ℝ) (k : ℕ) (f : Fin k → Slot n → ℂ) :
    fieldWord U m k f = ∑ s : Fin k → Slot n, (∏ j, f j (s j)) *
      fieldWord U m k (fun j i => if i = s j then 1 else 0) := by
  classical
  have key : ∀ t : Fin k → Slot n, ∏ j, f j (t j) =
      ∑ s : Fin k → Slot n, (∏ j, f j (s j)) * ∏ j, (if t j = s j then (1 : ℂ) else 0) := by
    intro t
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hs
      have h0 : ∏ j, (if t j = s j then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg (Ne.symm hj))
      rw [h0, mul_zero]
    · simp
  unfold fieldWord orderedWord
  rw [dif_neg slotCount_ne_zero]
  simp only [dif_neg (slotCount_ne_zero (n := n))]
  split_ifs with h
  · simp only [mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [key fun j => (slotOrder n).symm (π _), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  · simp

theorem fieldWord_cast (U : Config n) (m : ℝ) {k : ℕ} (l : List (Slot n)) (h : l.length = k) :
    (fieldWord U m l.length fun j i => if i = l.get j then 1 else 0) =
      fieldWord U m k fun j i => if i = l.get (Fin.cast h.symm j) then 1 else 0 := by
  subst h
  rfl

/-- The Berezin functional on a product of generators. -/
theorem berezin_word (U : Config n) (m : ℝ) {k : ℕ} (s : Fin k → Slot n) :
    berezin U m (List.ofFn fun j => FreeAlgebra.ι ℂ (s j)).prod =
      fieldWord U m k (fun j i => if i = s j then 1 else 0) := by
  have h1 : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)
      (List.ofFn fun j => FreeAlgebra.ι ℂ (s j)).prod =
      MonoidAlgebra.of ℂ (FreeMonoid (Slot n)) (FreeMonoid.ofList (List.ofFn s)) := by
    rw [map_list_prod, List.map_ofFn]
    have : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) ∘
        (fun j => FreeAlgebra.ι ℂ (s j)) =
        (fun x => MonoidAlgebra.of ℂ (FreeMonoid (Slot n)) (FreeMonoid.of x)) ∘ s := by
      funext j
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    rw [this, ← List.map_ofFn]
    generalize List.ofFn s = l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.prod_cons, ih, ← map_mul]; rfl
  unfold berezin
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change (Finsupp.linearCombination ℂ _) ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) _).coeff = _
  rw [h1, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
  rw [one_smul]
  erw [fieldWord_cast U m (List.ofFn s) (List.length_ofFn)]
  simp

/-- The Berezin functional on a product of linear fields. -/
theorem berezin_rows (U : Config n) (m : ℝ) {k : ℕ} (f : Fin k → Slot n → ℂ) :
    berezin U m (List.ofFn fun j => row (f j)).prod = fieldWord U m k f := by
  classical
  have h := (MultilinearMap.mkPiAlgebraFin ℂ k (Obs n)).map_sum
    (fun j (i : Slot n) => f j i • FreeAlgebra.ι ℂ i)
  rw [MultilinearMap.mkPiAlgebraFin_apply] at h
  change (List.ofFn fun j => row (f j)).prod = _ at h
  rw [h, map_sum, fieldWord_expand]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MultilinearMap.map_smul_univ, map_smul, MultilinearMap.mkPiAlgebraFin_apply, berezin_word,
    smul_eq_mul]

theorem expect_rows (β m : ℝ) {k : ℕ} (f : Config n → Fin k → Slot n → ℂ) :
    expect β m (fun U => (List.ofFn fun j => row (f U j)).prod) =
      XuGap.ActualFiniteSU2OverlapU01.expectation β m k f := by
  unfold expect expectation numerator
  simp only [berezin_rows]

/-- The constant observable: its mean is one when the denominator is not zero. -/
theorem expect_one (β m : ℝ) (h : denominator (n := n) β m ≠ 0) :
    expect (n := n) β m (fun _ => 1) = 1 := by
  have := expect_rows (n := n) β m (k := 0) (fun _ j => Fin.elim0 j)
  simpa [expectation_empty β m h] using this

end LatticeGap
