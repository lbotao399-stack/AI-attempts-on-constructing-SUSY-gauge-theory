import Su2Construction.BoxAlgebra

/-! A bound on the increase in radius of a common finite row expansion.
This controls both link dependence and the positions of all entries. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable {d b l : ℕ} [NeZero l] {x y : CoverSite}

variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}

variable {A B : BoxMatrix}

theorem boxRange.from_basis (h : ∀ (d : ℕ) (i : CoverSlot), inCube d i.1 →
    boxVector (d+b) (fun r U => boxRow r.geometry.n i ᵥ* A r U)) : boxRange b A := by
  intro d u hu
  induction hu with
  | basis i hi => exact h d i hi
  | zero =>
    simp only [Pi.zero_apply,Matrix.zero_vecMul]
    exact boxVector.zero
  | add _ _ hg hh =>
    simp only [Pi.add_apply,Matrix.add_vecMul]
    exact hg.add hh
  | smul hc _ hv =>
    simp only [Matrix.vecMul_smul]
    exact boxVector.smul (hc.mono (Nat.le_add_right _ _)) hv

theorem boxRange.mono (h : boxRange d A) (hd : d ≤ b) : boxRange b A :=
  fun {_} {_} hu => (h hu).mono (Nat.add_le_add_left hd _)

theorem boxRange.zero : boxRange d 0 := by
  intro b u hu
  simp only [Pi.zero_apply,Matrix.vecMul_zero]
  exact boxVector.zero

theorem boxRange.one : boxRange d 1 := by
  intro b u hu
  simp only [Pi.one_apply,Matrix.vecMul_one]
  exact hu.mono (Nat.le_add_right _ _)

theorem boxRange.add (h : boxRange d A) (g : boxRange d B) : boxRange d (A+B) := by
  intro b u hu
  simp only [Pi.add_apply,Matrix.vecMul_add]
  exact (h hu).add (g hu)

theorem boxRange.sub (h : boxRange d A) (g : boxRange d B) : boxRange d (A-B) := by
  intro b u hu
  simp only [Pi.sub_apply,Matrix.vecMul_sub]
  exact (h hu).sub (g hu)

theorem boxRange.neg (h : boxRange d A) : boxRange d (-A) := by
  intro b u hu
  simp only [Pi.neg_apply,Matrix.vecMul_neg]
  exact (h hu).neg

theorem boxRange.smul (h : boxRange d A) (z : ℂ) : boxRange d (z • A) := by
  intro b u hu
  convert (h hu).const_smul z using 1
  funext r U i
  simp only [Pi.smul_apply,Matrix.vecMul,dotProduct,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_left_comm z]

theorem boxRange.mul (h : boxRange d A) (g : boxRange b B) : boxRange (d+b) (A*B) := by
  intro i u hu
  rw [← Nat.add_assoc]
  simp only [Pi.mul_apply,← Matrix.vecMul_vecMul]
  exact g (h hu)

theorem boxRange.pow (h : boxRange d A) (k : ℕ) : boxRange (d*k) (A^k) := by
  induction k with
  | zero => rw [pow_zero]; exact boxRange.one
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem boxRange.sum {I : Type} (S : Finset I) (D : I → BoxMatrix)
    (h : ∀ i ∈ S, boxRange b (D i)) : boxRange b (∑ i ∈ S, D i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact boxRange.zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end XuGap.Su2Construction
end
