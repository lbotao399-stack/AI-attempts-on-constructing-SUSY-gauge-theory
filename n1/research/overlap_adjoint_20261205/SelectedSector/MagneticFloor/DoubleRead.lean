import SelectedSector.DoubleEmbedding

/-! Use actual matrix entries in the filled reference vector.
Apply the left and right multipliers before reading that entry.
They may include the internal face weights, mass and initial pairs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open scoped Matrix Matrix.L2OpNorm Kronecker
open Matrix
variable {Y σ : Type} [TopologicalSpace Y] [CompactSpace Y] [Fintype σ] [DecidableEq σ]
variable (d : HalfMatrix Y σ)

def doubleRead (i j : σ) (l r : HalfMatrix Y σ) : BothMatrix Y σ →L[ℝ] C(Y × Y, ℂ) :=
  ((Matrix.entryLinearMap ℝ ℂ (i,i) (j,j)).toContinuousLinearMap.compLeftContinuousCompact
    (Y × Y)).comp (ContinuousLinearMap.mulLeftRight ℝ _ (doublePlane l l) (doublePlane r r))

theorem double_entry (hd : d*d=1) (i j : σ) (l r x : HalfMatrix Y σ)
    {p : Bool} (h : x ∈ stripe d p) (v w : Y) :
    doubleRead i j l r ((doubleEmbedding d hd).square p x) (v,w) =
      conj ((l*x*r) v i j) * (l*x*r) w i j := by
  rw [double_square d hd h]
  change (doublePlane l l * doublePlane x x * doublePlane r r) (v,w) (i,i) (j,j) = _
  rw [double_mul,double_mul,double_matrix]

variable [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

theorem double_factor (hd : d*d=1) (i j : σ) (l r : HalfMatrix Y σ)
    (p : Bool) (x : HalfMatrix Y σ) (h : x ∈ (doubleEmbedding d hd).degree p) :
    ∃ f : Y → ℂ, Integrable f μ ∧ ∀ v w,
      doubleRead i j l r ((doubleEmbedding d hd).square p x) (v,w) = conj (f v) * f w :=
  ⟨fun v => (l*x*r) v i j,
    ((l*x*r).continuous.matrix_elem i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),double_entry d hd i j l r x (p:=p) h⟩

#print axioms XuGap.SelectedSector.doubleRead
#print axioms XuGap.SelectedSector.double_entry
#print axioms XuGap.SelectedSector.double_factor
end XuGap.SelectedSector
