import Su2Spatial.CellRow

/-! The matrix argument of Su2Thermal.WilsonRange now preserves measurable row coefficients with a finite bound in each box. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

variable {A B : BoxMatrix}

theorem cellRange.from_basis (h : ∀ (d : ℕ) (i : CoverSlot), inCell d i.1 →
    cellVector (d+b) (fun r U => boxRow r.geometry.n i ᵥ* A r U)) : cellRange b A := by
  intro d u hu
  induction hu with
  | basis i hi => exact h d i hi
  | zero =>
    simp only [Pi.zero_apply,Matrix.zero_vecMul]
    exact cellVector.zero
  | add _ _ hg hh =>
    simp only [Pi.add_apply,Matrix.add_vecMul]
    exact hg.add hh
  | smul hc _ hv =>
    simp only [Matrix.vecMul_smul]
    exact cellVector.smul (hc.mono (Nat.le_add_right _ _)) hv

theorem cellRange.mono (h : cellRange d A) (hd : d ≤ b) : cellRange b A :=
  fun {_} {_} hu => (h hu).mono (Nat.add_le_add_left hd _)

theorem cellRange.zero : cellRange d 0 := by
  intro b u hu
  simp only [Pi.zero_apply,Matrix.vecMul_zero]
  exact cellVector.zero

theorem cellRange.one : cellRange d 1 := by
  intro b u hu
  simp only [Pi.one_apply,Matrix.vecMul_one]
  exact hu.mono (Nat.le_add_right _ _)

theorem cellRange.add (h : cellRange d A) (g : cellRange d B) : cellRange d (A+B) := by
  intro b u hu
  simp only [Pi.add_apply,Matrix.vecMul_add]
  exact (h hu).add (g hu)

theorem cellRange.sub (h : cellRange d A) (g : cellRange d B) : cellRange d (A-B) := by
  intro b u hu
  simp only [Pi.sub_apply,Matrix.vecMul_sub]
  exact (h hu).sub (g hu)

theorem cellRange.neg (h : cellRange d A) : cellRange d (-A) := by
  intro b u hu
  simp only [Pi.neg_apply,Matrix.vecMul_neg]
  exact (h hu).neg

theorem cellRange.smul (h : cellRange d A) (z : ℂ) : cellRange d (z • A) := by
  intro b u hu
  convert (h hu).const_smul z using 1
  funext r U i
  simp only [Pi.smul_apply,Matrix.vecMul,dotProduct,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_left_comm z]

theorem cellRange.mul (h : cellRange d A) (g : cellRange b B) : cellRange (d+b) (A*B) := by
  intro i u hu
  rw [← Nat.add_assoc]
  simp only [Pi.mul_apply,← Matrix.vecMul_vecMul]
  exact g (h hu)

theorem cellRange.pow (h : cellRange d A) (k : ℕ) : cellRange (d*k) (A^k) := by
  induction k with
  | zero => rw [pow_zero]; exact cellRange.one
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem cellRange.sum {I : Type} (S : Finset I) (D : I → BoxMatrix)
    (h : ∀ i ∈ S, cellRange b (D i)) : cellRange b (∑ i ∈ S, D i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact cellRange.zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Thermal.Su2Construction
end
