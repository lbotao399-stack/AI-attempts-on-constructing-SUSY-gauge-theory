import SeaFloor.Distinct

/-! Each column pays exactly for the diagonal return of the two-step path. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
variable {n : ℕ}

theorem inner_at (j : Slot n) (v : Vec n) : ⟪basisCol j,v⟫_ℂ = v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i, v i * star ((1 : Op n) i j)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ e
    simp [Matrix.one_apply,e]
  · simp

theorem column_diag (A : Op n) (j : Slot n) :
    columnMass A j = ((star A * A) j j).re := by
  have e := adj_square (star A) (basisCol j)
  rw [star_star,inner_at,basis_image] at e
  rw [column_eq]
  exact (congrArg Complex.re e).symm

theorem return_formula (T : Op n) (hl : star T * T = 1) (hr : T * star T = 1)
    (j : Slot n) : columnMass (T - star T) j = 2 - 2 * ((T*T) j j).re := by
  rw [column_diag,star_sub,star_star,sub_mul,mul_sub,mul_sub,hl,hr,← star_mul]
  simp only [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re,Matrix.star_apply,
    Complex.star_def,Complex.conj_re]
  ring

#print axioms XuGap.SeaFloor.inner_at
#print axioms XuGap.SeaFloor.column_diag
#print axioms XuGap.SeaFloor.return_formula

end XuGap.SeaFloor
