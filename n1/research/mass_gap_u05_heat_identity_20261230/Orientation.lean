import ThermalWords.StartingScalar
import ThermalWords.TopMass
import XuGap.ChargeOrientation

/-! Normalization of the top reading from the original site, spin and color orientation of the Pfaffian. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable [NeZero n] [CompleteSpace A]
variable {V K : A} {u : ℝ} {R : Op n}
open XuGap.OriginalMeasure

theorem scale_vacuum (S : Op n) (z : ℂ) :
    pfaffianOrdered (slotCount n) (orderedMatrix (z • S)) =
      z ^ pairCount n * pfaffianOrdered (slotCount n) (orderedMatrix S) := by
  haveI := slot_nonzero n
  have b : 0 + 2 * pairCount n = slotCount n := by rw [zero_add,double_count]
  unfold pfaffianOrdered
  rw [ordered_balance _ _ b,ordered_balance _ _ b,← mul_div_assoc]
  simp only [alternate,XuGap.OriginalMeasure.integrand,XuGap.OriginalMeasure.pairs,orderedMatrix,Matrix.smul_apply,smul_eq_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem charge_source (he : Even n) :
    source ((1/2:ℂ) • (1:Op n)) (Fin.elim0 : Fin 0 → Slot n) =
      (1/2:ℂ)^pairCount n := by
  rw [source,Matrix.mul_smul,Matrix.mul_one]
  have a : (fun (j : Fin 0) (i : Fin (slotCount n)) =>
      if (slotOrder n).symm i = (Fin.elim0 j : Slot n) then (1:ℂ) else 0) =
        fun j => Fin.elim0 j := by funext j; exact j.elim0
  rw [a,← pfaffianOrdered,scale_vacuum,charge_orientation he,mul_one]

theorem reference_skew (n : ℕ) : Skew (orderedMatrix (charge * ((1/2:ℂ) • (1:Op n)))) := by
  rw [Matrix.mul_smul,Matrix.mul_one]
  intro i j
  change (1/2:ℂ) * orderedMatrix (charge (n:=n)) j i = -((1/2:ℂ) * orderedMatrix charge i j)
  rw [skew_lifted_charge n i j,mul_neg]

theorem leading_start (h : Filled F occupation) (v : BaseState F V) (hv : F.vacuum V = 1)
    (e : Hᵀ * J = J * H) (he : Even n) : leading F V H 0 = 2 ^ pairCount n := by
  have a := all_ranks F h one_ne_zero (equation_zero F h v e)
    (reference_skew n) (Fin.elim0 : Fin 0 → Slot n)
  have t : mixed F 1 = col F true := funext fun i => by simp [mixed,surplus]
  rw [charge_source he,t] at a
  have q : productRows (col F true) (Fin.elim0 : Fin 0 → Slot n) = 1 := by
    simp [productRows]
  rw [q,one_mul] at a
  have z : F.vacuum (seed F V H 0) = 1 := by rw [seed,flow_zero,one_mul,vacuum_start F h,hv]
  rw [z,one_div,inv_pow] at a
  have p := congrArg ((2:ℂ)^pairCount n * ·) a
  simp only [mul_one,mul_inv_cancel_left₀ (by norm_num : (2:ℂ)^pairCount n ≠ 0)] at p
  exact p.symm

#print axioms ThermalWords.scale_vacuum
#print axioms ThermalWords.charge_source
#print axioms ThermalWords.reference_skew
#print axioms ThermalWords.leading_start

end ThermalWords
end
