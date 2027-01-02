import TargetBareCloverActualHardTwoRadialLift432
import Step05ActualNativeFirstLiftedAffineMean432

/-! Reentry of the literal actual first stationary hard linear jet on
its physical centered cut. The exact original centered shift is copied
from ActualOccupiedCenteredCellCoordinateChart432. The read body is the
literal actualFirstHardMid1_432 in the historical first uncut Wilson
stationary source; the missing FirstStationaryPotential abbreviation is
expanded as its actual stored Paper link×color function, under a distinct
name. Both actual local fine link reads are explicit, no global affine
periodic field, stationary Hessian or soft root selector asserted. -/
namespace Step17Source.Occupied.Marked
open Paper TargetBareClover TargetReconstruction
open TargetReconstruction.BareTurned
noncomputable section
variable (N:ℕ+)(L:ℕ)

def actualCenteredFineShift (cut:Paper.Lattice N):Paper.Lattice N:=
  fun μ=>cut μ+1-(((L-1)/2:ℕ):ZMod N.val)

variable {N}

def actualFirstHardMidLiftedRead432 (L:ℕ)(cutF:Paper.Lattice N)
    (A:((Paper.Lattice (N*2)×Fin 4)×Fin 3)→ℝ):
    ((Paper.Lattice N×Fin 4)×Fin 3)→ℝ:=
  fun e=>let x:=Paper.fineSite (e.1.1+actualCenteredFineShift N L cutF)
    A ((x,e.1.2),e.2)+A ((x+Paper.unitStep e.1.2,e.1.2),e.2)

theorem actualFirstCenteredHardAffinePhysical432 (L:ℕ)(hL:0<L)
    (cutF x:Paper.Lattice N)(y:Point)(i:Fin 4)(c:Fin 3)
    (A:((Paper.Lattice (N*2)×Fin 4)×Fin 3)→ℝ)
    (b:Fin 4→Fin 4→ℝ)(hdiag:∀i,b i i=0)
    (h0:A ((seenPoint x (liftedHardFine y),i),c)=
      firstLiftedAffine432 b (1/(2*(L:ℝ))^2) (fun j=>2*y j) i)
    (h1:A ((seenPoint x (liftedHardFine y+displacement i true),i),c)=
      firstLiftedAffine432 b (1/(2*(L:ℝ))^2)
        (fun j=>2*y j+firstLiftedAxis432 i j) i) :
    actualFirstHardMidLiftedRead432 L cutF A
      ((liftedMid x y-actualCenteredFineShift N L cutF,i),c)=
      firstLiftedAffine432 b (1/(L:ℝ)^2) y i:=by
  unfold actualFirstHardMidLiftedRead432
  simp only [sub_add_cancel]
  rw [←liftedHardFineNext,←liftedHardFineSite,h0,h1]
  exact actualFirstHardTwoAffineLift432 b hdiag L hL y i

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCenteredHardAffinePhysical432
