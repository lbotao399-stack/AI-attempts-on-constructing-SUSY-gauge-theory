import Mathlib

namespace XuGap.MagneticProjection947

section Ring
variable {R : Type*} [Ring R]

/-- Algebraic normality of the finite overlap row attached to occupied
projection F and the plus chirality projection P. In a *-ring, the second
factor here is exactly the adjoint if P,F are selfadjoint. -/
theorem overlap_projection_normal (P F : R) (hP : P*P=P) (hF : F*F=F) :
    (P*F+(1-P)*(1-F))*(F*P+(1-F)*(1-P)) =
      (F*P+(1-F)*(1-P))*(P*F+(1-P)*(1-F)) := by
  have rP (x : R) : P*(P*x)=P*x := by rw [←mul_assoc,hP]
  have rF (x : R) : F*(F*x)=F*x := by rw [←mul_assoc,hF]
  noncomm_ring
  simp only [rP,rF,hP,hF]
  abel

/-- Paired block intertwining: C maps a positive eigenvector of the plus
overlap square to the opposite block at the same eigenvalue. -/
theorem paired_block_intertwining (P F : R) (hP : P*P=P) (hF : F*F=F) :
    ((1-P)*(1-F)*(1-P))*((1-P)*F*P) =
      ((1-P)*F*P)*(P*F*P) := by
  have rP (x : R) : P*(P*x)=P*x := by rw [←mul_assoc,hP]
  have rF (x : R) : F*(F*x)=F*x := by rw [←mul_assoc,hF]
  noncomm_ring
  simp only [rP,rF,hP,hF]
  abel

/-- Algebraic squared transition: C' C = A-A². This rules out a zero
partner for an eigenvalue not equal to 0 or 1. -/
theorem paired_block_square (P F : R) (hP : P*P=P) (hF : F*F=F) :
    (P*F*(1-P))*((1-P)*F*P) = P*F*P-(P*F*P)*(P*F*P) := by
  have rP (x : R) : P*(P*x)=P*x := by rw [←mul_assoc,hP]
  have rF (x : R) : F*(F*x)=F*x := by rw [←mul_assoc,hF]
  noncomm_ring
  simp only [rP,rF,hP,hF]
  abel

end Ring

section Linear
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem paired_nontrivial_eigenvector
    (P F : E →ₗ[ℂ] E) (hP : P*P=P) (hF : F*F=F)
    (u : E) (hu : u ≠ 0) (l : ℂ) (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    (hAu : (P*F*P) u = l • u) :
    let w := ((1-P)*F*P) u
    w ≠ 0 ∧ ((1-P)*(1-F)*(1-P)) w = l • w := by
  dsimp
  constructor
  · intro hw
    change ((1-P)*F*P) u = 0 at hw
    have hS' : (P*F*(1-P)) (((1-P)*F*P) u) =
        (P*F*P) u - (P*F*P) ((P*F*P) u) :=
      congrArg (fun T : E →ₗ[ℂ] E => T u) (paired_block_square P F hP hF)
    rw [hw,map_zero,hAu,map_smul,hAu,smul_smul,←sub_smul] at hS'
    have hh : l - l*l ≠ 0 := by
      rw [show l-l*l=l*(1-l) by ring]
      exact mul_ne_zero hl0 (sub_ne_zero.mpr (Ne.symm hl1))
    exact (smul_ne_zero hh hu) hS'.symm
  · have hI' : ((1-P)*(1-F)*(1-P)) (((1-P)*F*P) u) =
        ((1-P)*F*P) ((P*F*P) u) :=
      congrArg (fun T : E →ₗ[ℂ] E => T u) (paired_block_intertwining P F hP hF)
    rw [hAu,map_smul] at hI'
    exact hI'

end Linear
end XuGap.MagneticProjection947

#print axioms XuGap.MagneticProjection947.overlap_projection_normal
#print axioms XuGap.MagneticProjection947.paired_block_intertwining
#print axioms XuGap.MagneticProjection947.paired_block_square
#print axioms XuGap.MagneticProjection947.paired_nontrivial_eigenvector
