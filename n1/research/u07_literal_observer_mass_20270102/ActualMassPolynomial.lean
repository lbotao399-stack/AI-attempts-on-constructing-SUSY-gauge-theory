import n1.research.u07_literal_observer_mass_20270102.ActualMassRow
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Finite source polynomial on the actual native U01 matrix and actual
ordered Berezin coefficients, including singular configurations.
It does not divide by a local Pfaffian. This is a finite native algebra
bridge, not an integrated all-depth source generator.
-/
noncomputable section
open scoped BigOperators Matrix Polynomial
namespace U07ActualMassPolynomial
open XuGap.ActualFiniteSU2OverlapU01
open Polynomial MeasureTheory

abbrev CP := Polynomial ℂ

/-- Every chosen physical mass factor is labelled by its actual pair
position; all other positions retain their original factor. -/
theorem affine_product_expansion {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℂ) :
    (∏ i ∈ s, (C (a i) + X * C (b i) : CP)) =
      ∑ t ∈ s.powerset, C ((∏ i ∈ t, b i) * (∏ i ∈ s \ t, a i)) * X^t.card := by
  calc
    _ = ∏ i ∈ s, (X * C (b i) + C (a i) : CP) := by
      apply Finset.prod_congr rfl
      intro i _
      exact add_comm _ _
    _ = _ := by
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp only [← map_prod C]
      rw [mul_assoc, ← C_mul]
      ring

theorem affine_productCoeff {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℂ) (d : ℕ) :
    (∏ i ∈ s, (C (a i) + X * C (b i) : CP)).coeff d =
      ∑ t ∈ s.powerset, if t.card=d then
        (∏ i ∈ t, b i) * (∏ i ∈ s \ t, a i) else 0 := by
  rw [affine_product_expansion]
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t.card=d
  · simp [h]
  · have h' : d≠t.card := Ne.symm h
    simp [h,h']

/-- Polynomial version of the *literal* native orderedWord.
Same permutation, slot order, pairs and prefactor. The factor
1/(2^r r!) is a constant polynomial, not division by the vacuum. -/
def orderedWordPoly (N k : ℕ) (A : Matrix (Fin N) (Fin N) CP)
    (f : Fin k → Fin N → ℂ) : CP :=
  if hN : N=0 then if k=0 then 1 else 0 else
    if k≤N ∧ (N-k)%2=0 then
      let r := (N-k)/2
      let iAt : ℕ → Fin N := fun i => ⟨i%N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
      (∑ π : Equiv.Perm (Fin N), C (((Equiv.Perm.sign π : ℤ):ℂ)) *
        (∏ j : Fin k, C (f j (π (iAt j.val)))) *
        (∏ j : Fin r, A (π (iAt (k+2*j.val))) (π (iAt (k+2*j.val+1)))))
        * C (((2:ℂ)^r * (Nat.factorial r:ℂ))⁻¹)
    else 0

theorem eval_orderedWordPoly (N k : ℕ)
    (A : Matrix (Fin N) (Fin N) CP) (f : Fin k → Fin N → ℂ) (z : ℂ) :
    (orderedWordPoly N k A f).eval z =
      orderedWord N k (fun i j => (A i j).eval z) f := by
  classical
  by_cases hN : N=0
  · by_cases hk : k=0 <;> simp [orderedWordPoly,orderedWord,hN,hk]
  · by_cases h : k≤N ∧ (N-k)%2=0
    · change (evalRingHom z) (orderedWordPoly N k A f) = _
      have hC (x : ℂ) : (evalRingHom z) (C x) = x := by simp
      simp only [orderedWordPoly,orderedWord,dif_neg hN,if_pos h,map_mul,map_sum,map_prod,hC,div_eq_mul_inv]; rfl
    · simp [orderedWordPoly,orderedWord,hN,h]

/-- Affine polynomial of the true native ordered Majorana matrix.
No reconstructed protected or arbitrary background operator. -/
def massMatrixPoly {n : ℕ} [NeZero n] (U : Config n) :
    Matrix (Fin (slotCount n)) (Fin (slotCount n)) CP :=
  fun i j =>
    C (orderedMatrix (majoranaMatrix U 0) i j) +
      X * C (orderedMatrix (charge * (1-overlap U)) i j)

theorem massMatrixPoly_eval {n : ℕ} [NeZero n] (U : Config n)
    (m : ℝ) (i j : Fin (slotCount n)) :
    (massMatrixPoly U i j).eval (m:ℂ) = orderedMatrix (majoranaMatrix U m) i j := by
  rw [U07ActualMassRow.majorana_exact_increment]
  simp [massMatrixPoly,orderedMatrix, Matrix.add_apply,Matrix.smul_apply]
  ring

def fieldWordPoly {n : ℕ} [NeZero n] (U : Config n) (k : ℕ)
    (f : Fin k → Slot n → ℂ) : CP :=
  orderedWordPoly (slotCount n) k (massMatrixPoly U) (fun j i => f j ((slotOrder n).symm i))

theorem fieldWordPoly_eval {n : ℕ} [NeZero n] (U : Config n)
    (m : ℝ) (k : ℕ) (f : Fin k → Slot n → ℂ) :
    (fieldWordPoly U k f).eval (m:ℂ)=fieldWord U m k f := by
  unfold fieldWordPoly fieldWord
  rw [eval_orderedWordPoly]
  congr 1
  ext i j
  exact massMatrixPoly_eval U m i j

def vacuumPoly {n : ℕ} [NeZero n] (U : Config n) : CP :=
  fieldWordPoly U 0 (fun j => Fin.elim0 j)

theorem vacuumPoly_eval {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) :
    (vacuumPoly U).eval (m:ℂ) = vacuum U m := by
  rw [vacuumPoly,fieldWordPoly_eval,fieldWord_empty]

def leftSourcePoly {n : ℕ} [NeZero n] (U : Config n) (k : ℕ)
    (f : Fin k → Slot n → ℂ) : CP :=
  C ((-1:ℂ)^(k*(k-1)/2)) * fieldWordPoly U k f

theorem leftSourcePoly_eval {n : ℕ} [NeZero n] (U : Config n)
    (m : ℝ) (k : ℕ) (f : Fin k → Slot n → ℂ) :
    (leftSourcePoly U k f).eval (m:ℂ) = leftSourceCoefficient U m k f := by
  simp [leftSourcePoly,leftSourceCoefficient,fieldWordPoly_eval]

/-- The finite native field word has one affine mass factor per
ordered remaining pair and no hidden higher power. -/
theorem orderedWordPoly_degree (N k : ℕ)
    (A : Matrix (Fin N) (Fin N) CP) (f : Fin k → Fin N → ℂ)
    (hA : ∀ i j, (A i j).natDegree ≤ 1) :
    (orderedWordPoly N k A f).natDegree ≤ (N-k)/2 := by
  classical
  by_cases hN : N=0
  · by_cases hk : k=0 <;> simp [orderedWordPoly,hN,hk]
  · by_cases h : k≤N ∧ (N-k)%2=0
    · simp only [orderedWordPoly,dif_neg hN,if_pos h]
      apply (natDegree_mul_le).trans
      simp only [natDegree_C,add_zero]
      apply natDegree_sum_le_of_forall_le
      intro π _
      apply (natDegree_mul_le).trans
      have hc : (C (((Equiv.Perm.sign π : ℤ):ℂ)) *
        (∏ j : Fin k, C (f j (π ⟨j.val%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩)))).natDegree ≤ 0 := by
        apply (natDegree_mul_le).trans
        simp only [natDegree_C,zero_add]
        apply (natDegree_prod_le (Finset.univ : Finset (Fin k)) _).trans
        simp
      -- The remaining-pair indices are the literal same ordered ones.
      have hpair : ∀ B : Fin ((N-k)/2) → CP, (∀ j, (B j).natDegree≤1) →
          (∏ j, B j).natDegree ≤ (N-k)/2 := by
        intro B hB
        apply (natDegree_prod_le Finset.univ B).trans
        calc
          _ ≤ ∑ j : Fin ((N-k)/2), (1:ℕ) := by
            apply Finset.sum_le_sum
            intro j _
            exact hB j
          _ = _ := by simp
      simpa using add_le_add hc (hpair _ (fun _ => hA _ _))
    · simp [orderedWordPoly,hN,h]

theorem massMatrixPoly_degree {n : ℕ} [NeZero n] (U : Config n)
    (i j : Fin (slotCount n)) : (massMatrixPoly U i j).natDegree ≤ 1 := by
  unfold massMatrixPoly
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact (natDegree_mul_le).trans (by simp)

theorem fieldWordPoly_degree {n : ℕ} [NeZero n] (U : Config n)
    (k : ℕ) (f : Fin k → Slot n → ℂ) :
    (fieldWordPoly U k f).natDegree ≤ (slotCount n-k)/2 :=
  orderedWordPoly_degree _ _ _ _ (massMatrixPoly_degree U)

/-- Finite actual integrated source once coefficient integrability is
supplied from the genuine physical gauge support and bounded kernels.
No local division or mass-dependent vacuum identified with the zero
mass vacuum. -/
theorem actual_integrated_word_polynomial {n : ℕ} [NeZero n] (β m : ℝ)
    (k : ℕ) (f : Config n → Fin k → Slot n → ℂ)
    (hI : ∀ d ∈ Finset.range ((slotCount n-k)/2+1),
      MeasureTheory.Integrable
        (fun U => (gaugeDensity β U:ℂ) * (fieldWordPoly U k (f U)).coeff d)
        (linkMeasure n)) :
    numerator β m k f =
      ∑ d ∈ Finset.range ((slotCount n-k)/2+1),
        (∫ U : Config n, (gaugeDensity β U:ℂ) *
          (fieldWordPoly U k (f U)).coeff d ∂linkMeasure n) * (m:ℂ)^d := by
  classical
  unfold numerator
  simp_rw [← fieldWordPoly_eval]
  have he (U : Config n) :
      (fieldWordPoly U k (f U)).eval (m:ℂ) =
        ∑ d ∈ Finset.range ((slotCount n-k)/2+1),
          (fieldWordPoly U k (f U)).coeff d * (m:ℂ)^d :=
    eval_eq_sum_range' (Nat.lt_succ_of_le (fieldWordPoly_degree U k (f U))) _
  simp_rw [he,Finset.mul_sum,← mul_assoc]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_mul_const]
  · intro d hd
    exact (hI d hd).mul_const _

#print axioms U07ActualMassPolynomial.actual_integrated_word_polynomial
#print axioms U07ActualMassPolynomial.affine_productCoeff
#print axioms U07ActualMassPolynomial.eval_orderedWordPoly
#print axioms U07ActualMassPolynomial.fieldWordPoly_eval
#print axioms U07ActualMassPolynomial.vacuumPoly_eval
#print axioms U07ActualMassPolynomial.leftSourcePoly_eval
end U07ActualMassPolynomial
