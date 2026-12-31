import LatticeDag.Ordered.Bridge

/-!
# Normal ordering on one gluino or two

The two-letter contraction uses the actual charge matrix. In
particular it vanishes when the two letters have different sites.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag
open LatticeDag.Ordered LatticeDag.Exchange

namespace SectorGap.LocalOrder
variable {n : ℕ} [NeZero n]

theorem monomial (l : List (Slot n)) : order (mon l) = orderWord l := by
  have h : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) (mon l) =
      Finsupp.single (FreeMonoid.ofList l) (1 : ℂ) := by
    induction l with
    | nil => rw [mon_nil,map_one]; rfl
    | cons i l ih =>
      rw [mon_cons,map_mul,ih]
      have e : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n))
          (FreeAlgebra.ι ℂ i) = MonoidAlgebra.single (FreeMonoid.of i) (1 : ℂ) := by
        simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid,MonoidAlgebra.of_apply]
      rw [e]
      erw [MonoidAlgebra.single_mul_single]
      rw [one_mul]
      rfl
  rw [order,LinearMap.comp_apply]
  erw [h,Finsupp.linearCombination_single]
  rw [one_smul]
  rfl

theorem empty : order (1 : Obs n) = 1 := by
  simpa only [mon_nil,orderWord] using monomial (n := n) []

theorem letter (i : Slot n) :
    order (FreeAlgebra.ι ℂ i) = FreeAlgebra.ι ℂ i := by
  simpa [mon_cons,mon_nil,orderWord] using monomial [i]

theorem pair (i j : Slot n) :
    order (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j) =
      FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j - contact i j • (1 : Obs n) := by
  simpa [mon_cons,mon_nil,orderWord,Fin.sum_univ_one] using monomial [i,j]

theorem apart (i j : Slot n) (h : i.1 ≠ j.1) : contact i j = 0 := by
  simp [contact,charge,liftSpin,h]

theorem one_row (f : Slot n → ℂ) : order (row f) = row f := by
  simp only [row,map_sum,map_smul,letter]

theorem left_row (j : Slot n) (f : Slot n → ℂ) (h : ∀ i : Slot n, i.1 = j.1 → f i = 0) :
    order (row f * FreeAlgebra.ι ℂ j) = row f * FreeAlgebra.ι ℂ j := by
  simp only [row,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : i.1 = j.1
  · simp only [h i e,zero_smul]
  rw [apart i j e,zero_smul,sub_zero]

theorem right_row (i : Slot n) (f : Slot n → ℂ) (h : ∀ j : Slot n, j.1 = i.1 → f j = 0) :
    order (FreeAlgebra.ι ℂ i * row f) = FreeAlgebra.ι ℂ i * row f := by
  simp only [row,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,pair]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : j.1 = i.1
  · simp only [h j e,zero_smul]
  rw [apart i j (Ne.symm e),zero_smul,sub_zero]

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.monomial
#print axioms SectorGap.LocalOrder.empty
#print axioms SectorGap.LocalOrder.letter
#print axioms SectorGap.LocalOrder.pair
#print axioms SectorGap.LocalOrder.apart
#print axioms SectorGap.LocalOrder.one_row
#print axioms SectorGap.LocalOrder.left_row
#print axioms SectorGap.LocalOrder.right_row
