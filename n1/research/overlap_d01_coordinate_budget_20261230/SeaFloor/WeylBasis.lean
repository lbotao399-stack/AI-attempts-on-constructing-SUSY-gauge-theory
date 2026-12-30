import SeaFloor.Floor

/-! A coordinate is the zero-length transport and has a fixed Weyl sign before any sampling. -/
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

def signSpin (i : Fin 4) : ℝ := if i.val < 2 then 1 else -1

def unitRow (j : Slot n) : Row n := (1 : Op n) j

theorem spin_entry (i k : Fin 4) :
    gradingSpin k i = if k = i then (signSpin i : ℂ) else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [gradingSpin,signSpin]

theorem unit_dual (j : Slot n) : dual (unitRow j) = basisCol j := by
  unfold dual basisCol
  apply congrArg col
  funext i
  change star ((1 : Op n) j i) = _
  by_cases e : j = i <;> simp [Matrix.one_apply,e,Ne.symm,eq_comm]

theorem unit_norm (j : Slot n) : ‖col (unitRow j)‖ = 1 := by
  rw [← dual_norm,unit_dual,basis_norm]

theorem unit_weyl (j : Slot n) : Weyl (dual (unitRow j)) (signSpin j.2.1) := by
  refine ⟨by unfold signSpin; split <;> norm_num, ?_⟩
  rw [unit_dual,basis_image]
  ext i
  change chir i j = (signSpin j.2.1 : ℂ) * (1 : Op n) i j
  rcases i with ⟨x,k,a⟩
  rcases j with ⟨y,l,b⟩
  by_cases e : x = y <;> by_cases d : k = l <;> by_cases h : a = b <;>
    simp [chir,liftSpin,spin_entry,Matrix.one_apply,e,d,h]

variable [NeZero n]
theorem unit_root (j : Slot n) : Rooted (j.1,j.2.2) (fun _ => unitRow j) := by
  have e : (fun _ : Config n => unitRow j) = segment (.idle j.1) j.2.1 j.2.2 := by
    funext U i
    rcases i with ⟨x,k,a⟩
    rcases j with ⟨y,l,b⟩
    by_cases d : y = x
    · subst y
      by_cases h : l = k <;> by_cases f : b = a <;>
        simp [SeaRoots.segment,slotRow,readPath,boundary,adjoint_one,unitRow,Matrix.one_apply,h,f]
    · simp [SeaRoots.segment,slotRow,unitRow,Matrix.one_apply,d,Ne.symm d]
  rw [e]
  exact segment_root _ _ _

#print axioms XuGap.SeaFloor.signSpin
#print axioms XuGap.SeaFloor.unitRow
#print axioms XuGap.SeaFloor.spin_entry
#print axioms XuGap.SeaFloor.unit_dual
#print axioms XuGap.SeaFloor.unit_norm
#print axioms XuGap.SeaFloor.unit_weyl
#print axioms XuGap.SeaFloor.unit_root

end XuGap.SeaFloor
