import SeaEndpoint.Swap

/-! The reversed rooted row is the whole adjoint transporter, with its fixed seam phase removed. There is no discontinuous multiplier or postselected colour. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable {n : ℕ} [NeZero n] {x y : Site n} (p : Walk x y) (i : Fin 4) (b : Fin 3)

def incoming : Config n → Row n :=
  (boundary (.rev p))⁻¹ • SeaRoots.segment (.rev p) i b

theorem in_root : Rooted (y,b) (incoming p i b) :=
  SeaRoots.scaled _ (segment_root _ _ _)

theorem in_cont : Continuous (incoming p i b) :=
  show Continuous (fun U => (boundary (.rev p))⁻¹ • SeaRoots.segment (.rev p) i b U) from
    (continuous_const (y := (boundary (.rev p))⁻¹)).smul (segment_cont (.rev p) i b)

theorem in_unit (U : Config n) : ‖col (incoming p i b U)‖ = 1 := by
  have h := SeaGeometry.segment_unit (.rev p) i b U
  rw [incoming,Pi.smul_apply,col_scale,norm_smul,norm_inv,boundary_unit,inv_one,one_mul]
  nlinarith [norm_nonneg (col (SeaRoots.segment (.rev p) i b U))]

theorem in_entry (U : Config n) (j : Slot n) :
    incoming p i b U j =
      if j.1 = x ∧ i = j.2.1 then (entry p j.2.2 b U : ℂ) else 0 := by
  have e : boundary (.rev p) ≠ 0 := norm_ne_zero_iff.mp (by rw [boundary_unit]; exact one_ne_zero)
  rw [incoming,Pi.smul_apply,Pi.smul_apply,SeaRoots.segment,slotRow]
  split
  · rw [Matrix.smul_apply,smul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ e]
    rw [readPath,adjoint_inverse,Matrix.star_apply]
    simp [adMatrix,entry]
  · simp

theorem expand (U : Config n) :
    incoming p i b U =
      ∑ k : Fin 3, (entry p k b U : ℂ) • unitRow (x,i,k) := by
  funext j
  rcases j with ⟨z,l,c⟩
  rw [in_entry,Finset.sum_apply,Finset.sum_eq_single c]
  · by_cases hz : z = x
    · subst z
      by_cases hl : i = l <;> simp [unitRow,Matrix.one_apply,hl]
    · simp [unitRow,Matrix.one_apply,hz,Ne.symm hz]
  · intro k _ hk
    simp [unitRow,Matrix.one_apply,hk]
  · simp

#print axioms XuGap.SeaEndpoint.incoming
#print axioms XuGap.SeaEndpoint.in_root
#print axioms XuGap.SeaEndpoint.in_cont
#print axioms XuGap.SeaEndpoint.in_unit
#print axioms XuGap.SeaEndpoint.in_entry
#print axioms XuGap.SeaEndpoint.expand

end XuGap.SeaEndpoint
