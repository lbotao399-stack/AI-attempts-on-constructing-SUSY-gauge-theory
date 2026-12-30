import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! Original U07 actual moving-to-fixed observer energy target.
A,B,C are literal blocks of H−lambda I, H=D*D, in an orthogonal
basis of range P_t and ker B_t,N (realified physical Hilbert
space). C positive from the actual moving-observer kinetic floor.
S(p) means the literal earlier product B_s,t B_t,N kills p.
No independently chosen coarse Dirac or energy positivity. -/
namespace XuGap.ActualMovingIntermediateSchur851
open Matrix
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]
variable (A:Matrix I I ℝ)(B:Matrix J I ℝ)(C:Matrix J J ℝ)

def completion (p:I→ℝ):J→ℝ:=C⁻¹ *ᵥ (B *ᵥ p)
def energy (p:I→ℝ)(q:J→ℝ):ℝ:=
  p ⬝ᵥ (A *ᵥ p) + 2*(q ⬝ᵥ (B *ᵥ p)) + q ⬝ᵥ (C *ᵥ q)
def schurEnergy (p:I→ℝ):ℝ:=p ⬝ᵥ (A *ᵥ p) - completion B C p ⬝ᵥ (B *ᵥ p)

theorem actualCompletionSolve (hC:C.PosDef)(p:I→ℝ):
    C *ᵥ completion B C p=B *ᵥ p:=by
  have hInv:C*C⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
  unfold completion
  rw [Matrix.mulVec_mulVec,hInv,Matrix.one_mulVec]

theorem actualEnergyCompleteSquare (hC:C.PosDef)(p:I→ℝ)(q:J→ℝ):
    energy A B C p q=schurEnergy A B C p+
      (q+completion B C p) ⬝ᵥ (C *ᵥ (q+completion B C p)):=by
  let u:=completion B C p
  have hu:C *ᵥ u=B *ᵥ p:=actualCompletionSolve B C hC p
  have hCT:Cᵀ=C:=by simpa [Matrix.IsHermitian,Matrix.IsSymm] using hC.1
  have hcross:u ⬝ᵥ (C *ᵥ q)=q ⬝ᵥ (B *ᵥ p):=by
    calc
      _=u ⬝ᵥ (Cᵀ *ᵥ q):=by rw [hCT]
      _=q ⬝ᵥ (C *ᵥ u):=Matrix.dotProduct_transpose_mulVec C u q
      _=_:=by rw [hu]
  unfold energy schurEnergy
  change _=p ⬝ᵥ (A *ᵥ p)-u ⬝ᵥ (B *ᵥ p)+(q+u) ⬝ᵥ (C *ᵥ (q+u))
  rw [Matrix.mulVec_add,dotProduct_add,add_dotProduct,add_dotProduct,hcross,hu]
  ring

theorem actualEarlierKernelFloorIff (hC:C.PosDef)(S:(I→ℝ)→Prop):
    (∀ p q,S p→0≤energy A B C p q)↔
    (∀ p,S p→0≤schurEnergy A B C p):=by
  constructor
  · intro h p hp
    have hh:=h p (-completion B C p) hp
    rw [actualEnergyCompleteSquare A B C hC,neg_add_cancel,Matrix.mulVec_zero,dotProduct_zero,add_zero] at hh
    exact hh
  · intro h p q hp
    rw [actualEnergyCompleteSquare A B C hC]
    apply add_nonneg (h p hp)
    have hh:=hC.posSemidef.dotProduct_mulVec_nonneg (q+completion B C p)
    simpa using hh
end
end XuGap.ActualMovingIntermediateSchur851
#print axioms XuGap.ActualMovingIntermediateSchur851.actualCompletionSolve
#print axioms XuGap.ActualMovingIntermediateSchur851.actualEnergyCompleteSquare
#print axioms XuGap.ActualMovingIntermediateSchur851.actualEarlierKernelFloorIff
