import Mathlib

/-! Two independent copies of the whole half. Complex conjugation
acts entry by entry on the left, without a transpose. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open scoped Matrix Matrix.L2OpNorm Kronecker
open Matrix
variable {Y σ : Type} [TopologicalSpace Y] [CompactSpace Y] [Fintype σ] [DecidableEq σ]

abbrev HalfMatrix (Y σ : Type) [TopologicalSpace Y] := C(Y, Matrix σ σ ℂ)

abbrev BothMatrix (Y σ : Type) [TopologicalSpace Y] :=
  C(Y × Y, Matrix (σ × σ) (σ × σ) ℂ)

def doublePlane (a b : HalfMatrix Y σ) : BothMatrix Y σ :=
  ⟨fun p => ((a p.1).map (starRingEnd ℂ)) ⊗ₖ b p.2,
    continuous_matrix fun i j =>
      (Complex.continuous_conj.comp ((a.continuous.comp continuous_fst).matrix_elem i.1 j.1)).mul
        ((b.continuous.comp continuous_snd).matrix_elem i.2 j.2)⟩

omit [CompactSpace Y] [Fintype σ] [DecidableEq σ] in
theorem double_matrix (a b : HalfMatrix Y σ) (v w : Y) (i j k l : σ) :
    doublePlane a b (v,w) (i,k) (j,l) = conj (a v i j) * b w k l := rfl

omit [CompactSpace Y] [Fintype σ] in
theorem double_unit : doublePlane (1 : HalfMatrix Y σ) 1 = 1 := by
  apply ContinuousMap.ext
  intro p
  change ((1 : Matrix σ σ ℂ).map (starRingEnd ℂ)) ⊗ₖ (1 : Matrix σ σ ℂ) = 1
  rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_kronecker_one]

omit [CompactSpace Y] [DecidableEq σ] in
theorem double_mul (a b c d : HalfMatrix Y σ) :
    doublePlane a b * doublePlane c d = doublePlane (a*c) (b*d) := by
  apply ContinuousMap.ext
  intro p
  simp only [ContinuousMap.mul_apply,doublePlane,ContinuousMap.coe_mk,Matrix.map_mul,
    Matrix.mul_kronecker_mul]

#print axioms XuGap.SelectedSector.HalfMatrix
#print axioms XuGap.SelectedSector.BothMatrix
#print axioms XuGap.SelectedSector.doublePlane
#print axioms XuGap.SelectedSector.double_matrix
#print axioms XuGap.SelectedSector.double_unit
#print axioms XuGap.SelectedSector.double_mul
end XuGap.SelectedSector
