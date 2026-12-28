import XuGap.KernelTrace

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The dual number equation before any division by a vacuum

Multiplying the whole ket by an arbitrary scalar preserves the
identity. A front row of eigenvalue λ reduces the degree by λ.
-/

variable {I : Type} [Fintype I] [DecidableEq I]

def numberDegree (P : Matrix I I ℂ) (W : Ket I) (k : ℂ) : Prop :=
  ∀ a, W (numberRead P a) = k * W a

theorem numberDegree.of_columns (P : Matrix I I ℂ) (W : Ket I)
    (h : ∀ i a, W (remove (P.col i) a) = 0) : numberDegree P W P.trace := by
  intro a
  rw [numberRead,map_sum,Matrix.trace,sum_mul]
  apply sum_congr rfl
  intro i _
  have e := h i (raw (unitRow i) a)
  rw [remove_raw,map_sub,map_smul,smul_eq_mul,unitRow,dotProduct_single_one,sub_eq_zero] at e
  exact e.symm

variable {P : Matrix I I ℂ} {W : Ket I} {k : ℂ}

theorem numberDegree.scale (h : numberDegree P W k) (c : ℂ) : numberDegree P (c • W) k := by
  intro a
  change c * W (numberRead P a) = k * (c * W a)
  rw [h,mul_left_comm]

theorem numberDegree.front_step (h : numberDegree P W k) {x : Test I} {s : ℂ}
    (p : x ᵥ* P = s • x) : numberDegree P (front W x) (k-s) := by
  intro a
  change W (gen x * numberRead P a) = (k-s) * W (gen x * a)
  have e := h (gen x * a)
  rw [number_prepend,p,gen,map_smul,Algebra.smul_mul_assoc,map_add,map_smul,smul_eq_mul] at e
  rw [sub_mul,eq_sub_iff_add_eq,add_comm]
  exact e

theorem numberDegree.empty (h : numberDegree P W k) (a : W 1 ≠ 0) : k = 0 := by
  have e := h 1
  rw [number_empty,map_zero,eq_comm] at e
  exact (mul_eq_zero.mp e).resolve_right a

theorem radical_degree (r : XuGap.ActualU1FiniteRegulator) {U : r.gaugeConfig}
    (ha : gaugeDensity r.beta U ≠ 0) {V : Family r} (h : KillsRadical r U (V U)) :
    numberDegree (atom U 0) (weighted r V U) (modeCount r U) := by
  rw [← kernel_trace r ha]
  exact (numberDegree.of_columns _ _ (fun i => h _ (kernel_column r ha i))).scale _

#print axioms XuGap.OriginalMeasure.Occupied.numberDegree.of_columns
#print axioms XuGap.OriginalMeasure.Occupied.numberDegree.scale
#print axioms XuGap.OriginalMeasure.Occupied.numberDegree.front_step
#print axioms XuGap.OriginalMeasure.Occupied.numberDegree.empty
#print axioms XuGap.OriginalMeasure.Occupied.radical_degree

end XuGap.OriginalMeasure.Occupied
