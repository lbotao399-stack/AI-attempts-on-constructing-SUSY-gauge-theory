import XuGap.ActualStationaryRectangularEnds948
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual original compatible pair variation B→(1+zD)B.
One exact target-side relative factor generates the determinant,
inverse row and graph variation; no independent wave normalization
or conjugating the complex parameter. -/
noncomputable section
namespace XuGap.ActualStationaryRectangularRelative948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryRectangularCompression948
open XuGap.ActualStationaryRectangularRows948 XuGap.ActualStationaryRectangularEnds948
variable {F G J:Type*} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
  [Fintype J] [DecidableEq J]

theorem actual_displaced_row_factor (AF:Matrix J F ℂ) (B D:Matrix F F ℂ) (AG:Matrix J G ℂ)
    (P:Matrix F F ℂ) (H:Matrix G G ℂ) (L:Matrix (F⊕G) J ℂ)
    (hPP:P*P=P) (hLP:L*(transitionRow AF B AG*occupiedPair P H)=occupiedPair P H)
    (z:ℂ):
    transitionRow AF ((1+z • D)*B) AG*occupiedPair P H =
      (1+z • ((fromCols (AF*D*B*P) (0:Matrix J G ℂ))*L))*
        (transitionRow AF B AG*occupiedPair P H):=by
  let A:=transitionRow AF B AG*occupiedPair P H
  let Δ:=fromCols (AF*D*B*P) (0:Matrix J G ℂ)
  have hd:Δ*occupiedPair P H=Δ:=by
    unfold Δ occupiedPair
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,Matrix.mul_assoc,hPP]
  have he:Δ*L*A=Δ:=by rw [Matrix.mul_assoc,hLP,hd]
  have hvar:transitionRow AF ((1+z • D)*B) AG*occupiedPair P H=A+z • Δ:=by
    rw [row_project]
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,
        Matrix.add_mul,Matrix.smul_mul]
    dsimp only [A,Δ]
    rw [row_project]
    ext _ (_|_) <;> simp [Matrix.mul_assoc]
  rw [hvar,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,he]

omit [DecidableEq F] [DecidableEq G] in
theorem actual_relative_determinant (A:Matrix J (F⊕G) ℂ) (U:Matrix (F⊕G) J ℂ)
    (Δ:Matrix J J ℂ) (z:ℂ):
    (((1+z • Δ)*A)*U).det=(1+z • Δ).det*(A*U).det:=by
  rw [Matrix.mul_assoc,Matrix.det_mul]

omit [DecidableEq F] [DecidableEq G] [Fintype J] [DecidableEq J] in
theorem actual_relative_factor (AF:Matrix J F ℂ) (B D:Matrix F F ℂ)
    (K:Matrix F J ℂ) (T:Matrix G J ℂ) (P:Matrix F F ℂ)
    (hK:P*K=K):
    (fromCols (AF*D*B*P) (0:Matrix J G ℂ))*fromRows K T=AF*D*B*K:=by
  rw [Matrix.fromCols_mul_fromRows,Matrix.zero_mul,add_zero,Matrix.mul_assoc (AF*D*B) P K,hK]

omit [DecidableEq F] [DecidableEq J] in
theorem actual_log_trace (AF:Matrix J F ℂ) (B D:Matrix F F ℂ) (K:Matrix F J ℂ):
    Matrix.trace (AF*D*B*K)=Matrix.trace (internal AF B K*D):=by
  unfold internal
  calc
    _=Matrix.trace ((AF*D)*(B*K)):=by rw [Matrix.mul_assoc]
    _=Matrix.trace ((B*K)*(AF*D)):=Matrix.trace_mul_comm _ _
    _=_:=by simp only [Matrix.mul_assoc]

omit [DecidableEq F] [DecidableEq G] [DecidableEq J] in
theorem actual_graph_first (AF:Matrix J F ℂ) (AG:Matrix J G ℂ) (B D:Matrix F F ℂ)
    (K:Matrix F J ℂ) (T:Matrix G J ℂ) (H:Matrix G G ℂ):
    T*(AF*D*B*K)*AG*H=(particleEnd T AF)*D*(holeEnd B K AG H):=by
  unfold particleEnd holeEnd
  simp only [Matrix.mul_assoc]

end XuGap.ActualStationaryRectangularRelative948
end
#print axioms XuGap.ActualStationaryRectangularRelative948.actual_displaced_row_factor
#print axioms XuGap.ActualStationaryRectangularRelative948.actual_relative_determinant
#print axioms XuGap.ActualStationaryRectangularRelative948.actual_relative_factor
#print axioms XuGap.ActualStationaryRectangularRelative948.actual_log_trace
#print axioms XuGap.ActualStationaryRectangularRelative948.actual_graph_first
