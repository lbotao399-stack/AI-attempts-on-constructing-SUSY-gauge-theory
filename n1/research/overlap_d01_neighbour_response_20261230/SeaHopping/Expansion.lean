import SeaHopping.Contraction

/-! Recover the same invariant contraction by summing the nine bare pairs with one adjoint matrix entry on each. Both insertions keep their order. -/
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
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable (x : Site s.reference.geometry.n) (μ l : Fin 4)

theorem split_row (U : Field s) (a : Fin 3) :
    walkRow μ (x,l,a) U =
      coefficient (s:=s) x μ l •
        ∑ b : Fin 3, (entry (.edge x μ) a b U : ℂ) •
          unitRow (advance x μ,otherSpin μ l,b) := by
  change phase μ l • SeaRoots.segment (.edge x μ) (otherSpin μ l) a U = _
  rw [← seam_action,Pi.smul_apply,← mul_smul]
  apply congrArg (coefficient (s:=s) x μ l • ·)
  funext j
  rcases j with ⟨z,i,c⟩
  rw [Finset.sum_apply,Finset.sum_eq_single c]
  · by_cases hz : z = advance x μ
    · subst z
      by_cases hi : otherSpin μ l = i <;>
        simp [transport,slotRow,entry,adMatrix,unitRow,Matrix.one_apply,hi]
    · simp [transport,slotRow,hz,Ne.symm hz,unitRow,Matrix.one_apply]
  · intro b _ hb
    simp [unitRow,Matrix.one_apply,hb]
  · simp

include hs in
theorem atom_expansion (U : Field s) (c : ℝ) :
    colourAtom s x μ l U c = coefficient (s:=s) x μ l *
      ∑ a : Fin 3, ∑ b : Fin 3, (entry (.edge x μ) a b U : ℂ) *
        chargeAt s (readRow s (advance x μ,otherSpin μ l,b))
          (pairedFamily s (readRow s (x,l,a))) U c := by
  rw [colourAtom,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [charge_formula hs,pairedFamily,readRow,piece,← as_line,split_row x μ l U]
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [pairing,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

#print axioms XuGap.SeaHopping.split_row
#print axioms XuGap.SeaHopping.atom_expansion

end XuGap.SeaHopping
