import Su2Iteration.Left

/-! Infinitesimal substitution of an arbitrary linear generator into all exterior slots, with the full unnormalized quadratic insertion. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

def variation (Q : Op n) (p : Bra (Slot n)) : Bra (Slot n) :=
  ∑ i, gen (Q i) * contractLeft (coordinate i) p

theorem gen_move (p : Bra (Slot n)) (u : Test (Slot n)) : gen u * involute p = p * gen u :=
  (last_letter u p).symm

theorem variation_product (Q : Op n) (p q : Bra (Slot n)) :
    variation Q (p*q) = variation Q p * q + p * variation Q q := by
  simp only [variation,delete_product,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum,← mul_assoc,gen_move]

theorem gen_rows (M : Matrix (Slot n) (Slot l) ℂ) (u : Test (Slot n)) :
    ∑ i, u i • gen (M i) = gen (u ᵥ* M) := by
  have h : ∑ i, u i • M i = u ᵥ* M := by
    funext k
    simp [Finset.sum_apply,Matrix.vecMul,dotProduct]
  rw [← h,gen,map_sum]
  simp only [map_smul,gen]

theorem variation_letter (Q : Op n) (u : Test (Slot n)) :
    variation Q (gen u) = gen (u ᵥ* Q) := by
  rw [variation,← gen_rows]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gen,show contractLeft (coordinate i) (gen u) = algebraMap ℂ (Bra (Slot n)) (u i)
        from contractLeft_ι _ (coordinate i) u,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]

theorem variation_one (Q : Op n) : variation Q 1 = 0 := by
  simp only [variation,contractLeft_one,mul_zero,Finset.sum_const_zero]

def quadratic (H : Op n) : Bra (Slot n) :=
  ∑ i, gen (Pi.single i 1) * gen (H i)

def pairedRows (Q A : Op n) : Bra (Slot n) := ∑ i, gen (Q i) * gen (A i)

theorem trace_identity [NeZero n] {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0)
    (m : ℝ) (Q : Op n) (p : Bra (Slot n)) :
    fieldKet U m (variation Q p + pairedRows Q (majoranaMatrix U m) * p) =
      Q.trace * fieldKet U m p := by
  rw [variation,pairedRows,Finset.sum_mul,← Finset.sum_add_distrib,map_sum,
    Matrix.trace,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add,gen_swap (Q i),neg_mul,mul_assoc,map_neg,left_equation h,neg_neg,
    coordinate_step,map_sub,map_smul,smul_eq_mul,add_sub_cancel]
  rfl

end XuGap.Su2Construction.Block
end
