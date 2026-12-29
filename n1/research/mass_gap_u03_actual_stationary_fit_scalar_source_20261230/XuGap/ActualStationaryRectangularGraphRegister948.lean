import XuGap.ActualStationaryRectangularEnds948
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Actual Curvature (4), Rectangular (5) and stationary graph
roster. The physical coarse block is literally the T row of the
same compressed Gram inverse. Padding the target Gram by identity
permits the existing one-space jet/ordered roster algebra without
silently identifying rectangular dimensions or inverting zero. -/
noncomputable section
namespace XuGap.ActualStationaryRectangularGraphRegister948
open Matrix
open scoped Matrix BigOperators
open XuGap.ActualStationaryRectangularCompression948 XuGap.ActualStationaryRectangularRows948 XuGap.ActualStationaryRectangularEnds948
variable {F G J:Type*} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
  [Fintype J] [DecidableEq J]

omit [DecidableEq F] [DecidableEq J] in
theorem literal_coarse_row (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (AG:Matrix J G ℂ)
    (P:Matrix F F ℂ) (H:Matrix G G ℂ) (Q:Matrix J J ℂ)
    (hH:H.IsHermitian):
    (compressedRows AF B AG P H Q).toRows₂=(1-H)*AGᴴ*Q:=by
  unfold compressedRows compressedInverse
  rw [row_project,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul]
  simp only [Matrix.toRows₂_fromRows,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one,show Hᴴ=H from hH]

omit [DecidableEq F] [DecidableEq J] in
theorem literal_native_graph (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (AG:Matrix J G ℂ)
    (P:Matrix F F ℂ) (H:Matrix G G ℂ) (Q:Matrix J J ℂ) (hH:H.IsHermitian):
    outputGraph (compressedRows AF B AG P H Q).toRows₂ AG H =
      -((1-H)*(AGᴴ*Q*AG)*H):=by
  unfold outputGraph
  rw [literal_coarse_row AF B AG P H Q hH]
  simp only [Matrix.mul_assoc]

def gramPad (Z:Matrix J J ℂ):Matrix (J⊕G) (J⊕G) ℂ:=fromBlocks Z 0 0 1
def coarsePad (H:Matrix G G ℂ):Matrix (J⊕G) (J⊕G) ℂ:=fromBlocks 0 0 0 H
def columnPad (D:Matrix J G ℂ):Matrix (J⊕G) (J⊕G) ℂ:=fromBlocks 0 D 0 0
def braPad (Dd:Matrix G J ℂ):Matrix (J⊕G) (J⊕G) ℂ:=fromBlocks 0 0 Dd 0

omit [Fintype F] [DecidableEq F] in
theorem padded_inverse (Z Q:Matrix J J ℂ) (hZ:Z*Q=1) (hQ:Q*Z=1):
    gramPad (G:=G) Z*gramPad Q=1 ∧ gramPad (G:=G) Q*gramPad Z=1:=by
  simp [gramPad,Matrix.fromBlocks_multiply,hZ,hQ,Matrix.fromBlocks_one]

omit [Fintype F] [DecidableEq F] [DecidableEq G] [DecidableEq J] in
theorem padded_coarse_projector (H:Matrix G G ℂ) (hH:H*H=H):
    coarsePad (J:=J) H*coarsePad H=coarsePad (J:=J) H:=by
  simp [coarsePad,Matrix.fromBlocks_multiply,hH]

omit [Fintype F] [DecidableEq F] in
theorem padded_graph (H:Matrix G G ℂ) (D:Matrix J G ℂ) (Dd:Matrix G J ℂ) (Q:Matrix J J ℂ):
    -((1-coarsePad (J:=J) H)*(braPad Dd*gramPad Q*columnPad D)*coarsePad H)=
      coarsePad (J:=J) (-((1-H)*(Dd*Q*D)*H)):=by
  have h1:(1-coarsePad (J:=J) H)=fromBlocks (1:Matrix J J ℂ) 0 0 (1-H):=by
    rw [←Matrix.fromBlocks_one]
    ext i j; cases i <;> cases j <;> simp [coarsePad,Matrix.one_apply]
  rw [h1]
  simp [braPad,gramPad,columnPad,coarsePad,Matrix.fromBlocks_multiply]
  ext i j; cases i <;> cases j <;> simp

omit [Fintype F] [DecidableEq F] in
theorem padded_lower (H G0:Matrix G G ℂ):
    (1-coarsePad (J:=J) H)*coarsePad G0*coarsePad H=coarsePad (J:=J) ((1-H)*G0*H):=by
  have h1:(1-coarsePad (J:=J) H)=fromBlocks (1:Matrix J J ℂ) 0 0 (1-H):=by
    rw [←Matrix.fromBlocks_one]
    ext i j; cases i <;> cases j <;> simp [coarsePad,Matrix.one_apply]
  rw [h1]
  simp [coarsePad,Matrix.fromBlocks_multiply]

end XuGap.ActualStationaryRectangularGraphRegister948
end
#print axioms XuGap.ActualStationaryRectangularGraphRegister948.literal_coarse_row
#print axioms XuGap.ActualStationaryRectangularGraphRegister948.literal_native_graph
#print axioms XuGap.ActualStationaryRectangularGraphRegister948.padded_inverse
#print axioms XuGap.ActualStationaryRectangularGraphRegister948.padded_coarse_projector
#print axioms XuGap.ActualStationaryRectangularGraphRegister948.padded_graph
#print axioms XuGap.ActualStationaryRectangularGraphRegister948.padded_lower
