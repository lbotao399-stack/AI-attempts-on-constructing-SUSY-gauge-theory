import XuGap.ExteriorGaussian
import XuGap.CenteredAction

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Both signs of the auxiliary charge matrix have vacuum one
-/

variable {I : Type} [Fintype I]

structure Auxiliary (K : Matrix I I ℂ) (V : Ket I) : Prop where
  vacuum : V 1 = 1
  descend : ∀ f a, V (raw f a) = V (remove (f ᵥ* K) a)

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem quarter_det : (Complex.I • (1 : Op n)).det = 1 := by
  have h : Fintype.card (Slot n) = slotCount n := by
    rw [Fintype.card_congr (slotOrder n),Fintype.card_fin]
  rw [Matrix.det_smul,h,Matrix.det_one,mul_one,slotCount_eq,show 12*n^4 = 4*(3*n^4) by ring,
    pow_mul,show Complex.I ^ 4 = 1 by norm_num,one_pow]

theorem negative_vacuum (e : Even n) :
    pfaffianOrdered (slotCount n) (orderedMatrix (-charge (n := n))) = 1 := by
  let T := Complex.I • (1 : Op n)
  have t : Tᵀ * charge * T = -charge := by
    unfold T
    rw [Matrix.transpose_smul,Matrix.transpose_one,Algebra.smul_mul_assoc,one_mul,
      Algebra.mul_smul_comm,mul_one,smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [← t,vacuum_congruence _ _ (skew_lifted_charge n),charge_orientation e,
    one_mul,quarter_det]

theorem plus_auxiliary (e : Even n) : Auxiliary (-charge) (gaussian (charge (n := n))) where
  vacuum := (gaussian_empty _).trans (charge_orientation e)
  descend f a := by
    have t := gaussian_contact _ (skew_lifted_charge n) (f ᵥ* -charge) a
    rwa [Matrix.vecMul_vecMul,charge_inverse,Matrix.vecMul_one] at t

theorem minus_auxiliary (e : Even n) : Auxiliary charge (gaussian (-charge (n := n))) where
  vacuum := (gaussian_empty _).trans (negative_vacuum e)
  descend f a := by
    have h : Skew (orderedMatrix (-charge (n := n))) := by
      intro i j
      change -(orderedMatrix (charge (n := n)) j i) = - -(orderedMatrix charge i j)
      rw [skew_lifted_charge n i j]
    have t := gaussian_contact _ h (f ᵥ* charge) a
    rwa [Matrix.vecMul_vecMul,mul_neg,charge_square,neg_neg,Matrix.vecMul_one] at t

#print axioms XuGap.OriginalMeasure.Occupied.quarter_det
#print axioms XuGap.OriginalMeasure.Occupied.negative_vacuum
#print axioms XuGap.OriginalMeasure.Occupied.plus_auxiliary
#print axioms XuGap.OriginalMeasure.Occupied.minus_auxiliary

end XuGap.OriginalMeasure.Occupied
