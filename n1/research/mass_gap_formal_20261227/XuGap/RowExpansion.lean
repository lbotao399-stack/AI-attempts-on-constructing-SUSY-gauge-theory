import XuGap.RowCurl
import XuGap.HookDirections

/-!
# Arbitrary displacement row against a fixed null row

Separate the two components of the displacement row in the chosen
spin frame. Only the determinant along the retained row multiplies
the special scalar primitive.
-/
noncomputable section
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : HookFrame V} {s : V} {c : ℂ} {z t : WeylPair}

theorem frame_resolution (hd : frameDet z t = 1) (r : WeylPair) :
    frameDet r t • z + frameDet z r • t = r := by
  calc
    _ = frameDet z t • r := by
      ext j
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
        simp only [frameDet,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
    _ = r := by rw [hd,one_smul]

theorem row_resolution (hd : frameDet z t = 1) (r : WeylPair) (A : Fin 2 → V) :
    spinEval r A = frameDet r t • spinEval z A + frameDet z r • spinEval t A := by
  have e := congrArg (spinColumn A) (frame_resolution hd r)
  rw [map_add,map_smul,map_smul] at e
  exact e.symm

theorem HookFrame.first_expand (R : HookFrame V) (c : ℂ) (hd : frameDet z t = 1)
    (i : Fin 2) (r : WeylPair) :
    R.firstRow c z i r =
      frameDet r t • R.firstRow c z i z + frameDet z r • R.firstRow c z i t := by
  unfold firstRow j
  rw [row_resolution hd r,map_add,map_smul,map_smul,smul_add,
    smul_comm _ (frameDet r t),smul_comm _ (frameDet z r)]

def HookFrame.secondRow (R : HookFrame V) (c : ℂ) (z t : WeylPair) (B : V)
    (i k : Fin 2) (r : WeylPair) :=
  frameDet r t • diagonalRow B i k + frameDet z r • R.crossRow c z i k

theorem CurrentScalar.second (a : CurrentScalar R s c)
    (hd : frameDet z t = 1) {B : V} (hb : R.curlAt c z t B) (i k : Fin 2) (r : WeylPair) :
    R.p i r (R.firstRow c z k z) - R.p k z (R.firstRow c z i r) =
      R.q t (R.secondRow c z t B i k r) := by
  have h : R.p i r = frameDet r t • R.p i z + frameDet z r • R.p i t :=
    row_resolution hd r (R.d i)
  rw [h,R.first_expand c hd i r,HookFrame.secondRow]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,← hb.row,← a.cross hd]
  module

#print axioms XuGap.frame_resolution
#print axioms XuGap.row_resolution
#print axioms XuGap.HookFrame.first_expand
#print axioms XuGap.CurrentScalar.second
end XuGap
