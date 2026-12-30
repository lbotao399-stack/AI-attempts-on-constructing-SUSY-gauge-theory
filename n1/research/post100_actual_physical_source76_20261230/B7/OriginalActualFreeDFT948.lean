import OriginalActualFreeSpinBand948
import Mathlib.Analysis.Fourier.ZMod

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualFreeDFT948
open OriginalActualFreeSpinBand948
noncomputable section
variable (n : ℕ) [NeZero n]

abbrev Mesh := ZMod n
abbrev Fields := Mesh n → Mesh n → Mesh n → Mesh n → SpinMat

/-- Four successive exact finite Fourier transforms, with counting
normalization on the forward transform. No Fourier inversion premise. -/
def dft2 (E : Type) [AddCommGroup E] [Module ℂ E] :
    (Mesh n→Mesh n→E) ≃ₗ[ℂ] (Mesh n→Mesh n→E) :=
  (LinearEquiv.piCongrRight (fun _=>ZMod.dft)).trans ZMod.dft

def dft4 : Fields n ≃ₗ[ℂ] Fields n :=
  (LinearEquiv.piCongrRight (fun _=>LinearEquiv.piCongrRight (fun _=>dft2 n SpinMat))).trans
    (dft2 n (Mesh n→Mesh n→SpinMat))

/-- Actual AP half-character on the lifted canonical representatives,
one twist in each specified direction. -/
def shiftPhase (b:Fin 4→Bool) (x y z w : Mesh n) : ℂ :=
  Complex.exp (-Complex.I * (Real.pi:ℂ) / (n:ℂ) *
    ((if b 0 then x.val else 0 : ℕ) + (if b 1 then y.val else 0) +
      (if b 2 then z.val else 0) + (if b 3 then w.val else 0) : ℕ))

def apTwist (b:Fin 4→Bool) : Fields n ≃ₗ[ℂ] Fields n where
  toFun f x y z w := shiftPhase n b x y z w • f x y z w
  invFun f x y z w := (shiftPhase n b x y z w)⁻¹ • f x y z w
  left_inv f := by
    funext x y z w
    simp [smul_smul,shiftPhase,Complex.exp_ne_zero]
  right_inv f := by
    funext x y z w
    simp [smul_smul,shiftPhase,Complex.exp_ne_zero]
  map_add' f g := by
    funext x y z w
    exact smul_add _ _ _
  map_smul' c f := by
    funext x y z w
    change shiftPhase n b x y z w • (c • f x y z w) = c • (shiftPhase n b x y z w • f x y z w)
    exact smul_comm (shiftPhase n b x y z w) c (f x y z w)

def apDFT (b:Fin 4→Bool) : Fields n ≃ₗ[ℂ] Fields n :=
  (apTwist n b).trans (dft4 n)

def symbolAction (v:Mesh n→Mesh n→Mesh n→Mesh n→Fin 4→ℝ) (f:Fields n) : Fields n :=
  fun x y z w=>freeSpinW (v x y z w)*f x y z w

/-- Literal sampled real-symbol multiplier in AP Fourier coordinates.
The resolved actual alias vector (including principal alias) is the
argument v. -/
def freeAction (b:Fin 4→Bool) (v:Mesh n→Mesh n→Mesh n→Mesh n→Fin 4→ℝ)
    (f:Fields n) : Fields n :=
  (apDFT n b).symm (symbolAction n v (apDFT n b f))

omit [NeZero n] in
theorem symbolAction_sq (v:Mesh n→Mesh n→Mesh n→Mesh n→Fin 4→ℝ) (f:Fields n) :
    symbolAction n v (symbolAction n v f)=f := by
  funext x y z w
  simp only [symbolAction,← Matrix.mul_assoc,freeSpin_involution,Matrix.one_mul]

theorem freeAction_sq (b:Fin 4→Bool) (v:Mesh n→Mesh n→Mesh n→Mesh n→Fin 4→ℝ)
    (f:Fields n) : freeAction n b v (freeAction n b v f)=f := by
  simp [freeAction,symbolAction_sq]

end
end XuGap.OriginalActualFreeDFT948
#print axioms XuGap.OriginalActualFreeDFT948.dft4
#print axioms XuGap.OriginalActualFreeDFT948.apTwist
#print axioms XuGap.OriginalActualFreeDFT948.symbolAction_sq
#print axioms XuGap.OriginalActualFreeDFT948.freeAction_sq
