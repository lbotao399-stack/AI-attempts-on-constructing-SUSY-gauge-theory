import SeaHopping.Transport

/-! Invert the real colour rotation in the first slot. All labels on the right have common initial site x and end at y. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {x y : Site n} (p : Walk x y) (i : Fin 4) (a b : Fin 3)

omit [NeZero n] in
theorem sum_column (u : SU2) (c : Fin 3) :
    (∑ k : Fin 3, (adjColor u k b : ℂ) * (adjColor u k c : ℂ)) = if b = c then 1 else 0 := by
  have e := congrFun (congrFun (adjoint_unitaryL u) b) c
  simpa only [Matrix.mul_apply,Matrix.star_apply,adMatrix,Complex.star_def,Complex.conj_ofReal,
    Matrix.one_apply] using e

theorem inverse_rows (U : Config n) :
    unitRow (y,i,b) = ∑ k : Fin 3, (entry p k b U : ℂ) • transport p i k U := by
  funext j
  rcases j with ⟨z,l,c⟩
  rw [Finset.sum_apply]
  by_cases hz : z = y
  · subst z
    by_cases hi : i = l
    · subst l
      simp only [Pi.smul_apply,smul_eq_mul,transport,slotRow,true_and,if_true,and_self,
        adMatrix,entry,sum_column]
      simp [unitRow,Matrix.one_apply]
    · simp [unitRow,Matrix.one_apply,transport,slotRow,hi]
  · simp [unitRow,Matrix.one_apply,transport,slotRow,hz,Ne.symm hz]

theorem inverse_pair (X : Op n) (U : Config n) (w : Row n) :
    pairing X (unitRow (y,i,b)) w =
      ∑ k : Fin 3, (entry p k b U : ℂ) * pairing X (transport p i k U) w := by
  rw [inverse_rows p i b U,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [pairing,add_dotProduct,smul_dotProduct,smul_eq_mul]

#print axioms XuGap.SeaHopping.sum_column
#print axioms XuGap.SeaHopping.inverse_rows
#print axioms XuGap.SeaHopping.inverse_pair

end XuGap.SeaHopping
