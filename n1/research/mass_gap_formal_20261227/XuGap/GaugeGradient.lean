import XuGap.CurvedGradients
import XuGap.PairBoundary

/-!
# Derivative estimate on fine links of the two boxes

All seams are inside the steps and only the corrected plaquette
needs to be close to one. Use the chord in the fundamental group.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm Quaternion
namespace XuGap

variable {n : ℕ} [NeZero n] (b : PairBoundary) {U : BoxGauge n} {δ : ℝ}

def PairBoundary.transport (U : BoxGauge n) : SpinTransport (FullSlot n) :=
  match b with
  | .ap => physicalFrame U
  | .magnetic => magneticFrame U

def PairBoundary.face (U : BoxGauge n) (x : BoxSite n) (i j : Fin 4) : GaugeSU :=
  match b with
  | .ap => squarePath U x i j
  | .magnetic => magneticSquare U x i j

theorem PairBoundary.half (U : BoxGauge n) : (b.transport U).halfOverlap = b.dirac U := by
  cases b <;> rfl

theorem PairBoundary.grade (U : BoxGauge n) : (b.transport U).grade = spinGrade n := by
  cases b <;> rfl

omit [NeZero n] in
theorem PairBoundary.color_face (U : BoxGauge n) (x : BoxSite n) (i j : Fin 4) :
    adjColor (b.face U x i j) = adjColor (squarePath U x i j) := by
  cases b
  · rfl
  · exact magneticSquare_adj _ _ _ _

theorem PairBoundary.face_exchange (hd : 0 ≤ δ)
    (hu : ∀ x i j, i ≠ j → ‖(b.face U x i j : ℍ)-1‖ ≤ δ)
    (i j : Fin 4) (h : i ≠ j) :
    exchangeBound ((b.transport U).step i) ((b.transport U).step j) (2*δ) := by
  have he : ‖adjFace U i j - 1‖ ≤ 2*δ := by
    apply edgeMatrix_diag_sub_one _ (by positivity)
    intro x
    rw [← b.color_face]
    exact (adjColor_norm _).trans (mul_le_mul_of_nonneg_left (hu x i j h) (by norm_num))
  cases b
  · apply (fullShift_exchange U i j).trans
    have ha := (unitary (CBlock (SiteColor n))).mul_mem (adjShift_unitary U j) (adjShift_unitary U i)
    rwa [adjShift_square U h,← sub_one_mul,CStarRing.norm_mul_mem_unitary _ ha]
  · apply (magneticShift_exchange U i j).trans
    have ha := (unitary (CBlock (SiteColor n))).mul_mem (plainShift_unitary U j) (plainShift_unitary U i)
    rwa [plainShift_square U i j,← sub_one_mul,CStarRing.norm_mul_mem_unitary _ ha]

local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem PairBoundary.gradient (hd : 0 ≤ δ) (ht : δ ≤ 1/120)
    (hu : ∀ x i j, i ≠ j → ‖(b.face U x i j : ℍ)-1‖ ≤ δ)
    (v : SpinSpace (FullSlot n)) :
    ∑ i, ‖opB (1-(b.transport U).step i) v‖^2 ≤
      120*δ*‖v‖^2 + 28*‖opB (b.dirac U) v‖^2 := by
  have he := (b.transport U).gradient_bound (by positivity : 0 ≤ 2*δ) (by linarith)
    (b.face_exchange hd hu) v
  rwa [b.half,show 60*(2*δ) = 120*δ by ring] at he

end XuGap

#print axioms XuGap.PairBoundary.half
#print axioms XuGap.PairBoundary.grade
#print axioms XuGap.PairBoundary.color_face
#print axioms XuGap.PairBoundary.face_exchange
#print axioms XuGap.PairBoundary.gradient
