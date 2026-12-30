import SeaEndpoint.Average

/-! An old row may read the open path. Its root must transform by the physical pullback when only the other endpoint turns. -/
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
variable {n : ℕ} [NeZero n] {x y : Site n} (p : Walk x y)

def FixedAt (y : Site n) (v : Config n → Row n) : Prop :=
  ∀ (u : SU2) U, v (gauge (endChange y u) U) = pull (endChange y u) (v U)

theorem path_fixed (hne : x ≠ y) {z : Site n} (q : Walk x z) (i : Fin 4) (a : Fin 3) :
    FixedAt y (SeaRoots.segment q i a) := by
  intro u U
  apply pull_by
  rw [SeaRoots.segment,row_action,endpoints,adjoint_mul,adjoint_inverse,adjoint_mul,
    smul_mul_assoc,mul_assoc _ (star _),adjoint_unitaryL,mul_one,
    show endChange y u x = 1 by simp [endChange,hne],adjoint_one,one_mul]
  rfl

theorem row_fixed (j : Slot n) (hne : j.1 ≠ y) : FixedAt y (fun _ => unitRow j) := by
  intro u U
  apply pull_by
  change ((1 : Op n) * frame (endChange y u)) j = (1 : Op n) j
  rw [one_mul]
  ext k
  rcases j with ⟨x,i,a⟩
  rcases k with ⟨z,l,b⟩
  have hx : endChange y u x = 1 := if_neg hne
  by_cases hz : z = x
  · subst z
    simp [frame,blockShift,hx,adjoint_one,fiberColor_one,Matrix.one_apply]
  · simp [frame,blockShift,hz,Matrix.one_apply,Ne.symm hz]

#print axioms XuGap.SeaEndpoint.FixedAt
#print axioms XuGap.SeaEndpoint.path_fixed
#print axioms XuGap.SeaEndpoint.row_fixed

end XuGap.SeaEndpoint
