import Su2Iteration.Variation
import Su2Construction.AxialWard

/-! Skew symmetrization of the microscopic insertion in the original slot order. The factor two in the variation cancels the one half in the Majorana action. -/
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

theorem quadratic_smul (c : ℂ) (A : Op n) :
    quadratic (c • A) = c • quadratic A := by
  have he (i : Slot n) : (c • A) i = c • (A i) := rfl
  simp only [quadratic,Finset.smul_sum,gen,he,
    map_smul,mul_smul_comm]

theorem quadratic_add (A B : Op n) : quadratic (A+B) = quadratic A + quadratic B := by
  have he (i : Slot n) : (A+B) i = A i + B i := rfl
  simp only [quadratic,gen,he,map_add,mul_add,Finset.sum_add_distrib]

theorem quadratic_pair (Q A : Op n) : quadratic (Qᵀ * A) = pairedRows Q A := by
  have h (i : Slot n) : (Qᵀ * A) i = (Qᵀ i) ᵥ* A := rfl
  rw [quadratic]
  simp only [h,← gen_rows,Matrix.transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm,pairedRows]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : Q j = ∑ i, Q j i • ((Pi.single i 1 : Test (Slot n))) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = gen (∑ i, Q j i • (Pi.single i 1 : Test (Slot n))) * gen (A j) := by
      simp only [gen,map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,mul_smul_comm]
    _ = _ := by rw [← he]

theorem quadratic_double (Q A : Op n) (h : Aᵀ = -A) :
    quadratic (Qᵀ * A + A * Q) = (2:ℂ) • pairedRows Q A := by
  have hb : A * Q = -(Aᵀ * Q) := by rw [h,Matrix.neg_mul,neg_neg]
  have hs : pairedRows A Q = -pairedRows Q A := by
    rw [pairedRows,pairedRows,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => gen_swap _ _
  rw [quadratic_add,quadratic_pair,hb,← neg_one_smul ℂ (Aᵀ * Q),quadratic_smul,
    quadratic_pair,hs,neg_one_smul,neg_neg,two_smul]

theorem physical_skew [NeZero n] {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    (majoranaMatrix U m)ᵀ = -majoranaMatrix U m := by
  ext i j
  have he := skew_majorana β U m h (slotOrder n i) (slotOrder n j)
  simpa only [orderedMatrix,Equiv.symm_apply_apply,Matrix.transpose_apply,Matrix.neg_apply] using he

theorem physical_admitted [NeZero n] {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0) :
    U ∈ closure {V | backgroundWeight β 0 V ≠ 0} :=
  subset_closure (by simpa only [Set.mem_setOf_eq,zero_weight] using h)

def insertionMass [NeZero n] (U : Config n) (m : ℝ) : Bra (Slot n) :=
  (m:ℂ) • quadratic (charge * (1 - overlap U) * chir * (1 - overlap U))

theorem actual_bilinear [NeZero n] {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    pairedRows (axialQ U) (majoranaMatrix U m) = insertionMass U m := by
  have he := quadratic_double (axialQ U) (majoranaMatrix U m) (physical_skew h m)
  rw [axial_mass_hit U β (physical_admitted h),quadratic_smul,← smul_smul] at he
  exact (smul_right_injective (Bra (Slot n)) (by norm_num : (2:ℂ) ≠ 0)) he.symm

end XuGap.Su2Construction.Block
end
