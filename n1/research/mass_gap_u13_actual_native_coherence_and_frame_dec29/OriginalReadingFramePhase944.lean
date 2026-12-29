import Mathlib

/-! Actual Ordered Reading frame changes: left and right paired
enumerations need not have individual determinant +1, but their
phases are identical by the positive compressed determinant and
same true graph read. No independent normalization. -/
namespace XuGap
open Matrix
open scoped ComplexConjugate
noncomputable section
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem originalReadingFrameDet944 (A B D Dp:Matrix I I ℂ)
    (h: B*Dp=D*A)
    (hA:‖A.det‖=1) (hB:‖B.det‖=1)
    (hD:D.det=(‖D.det‖:ℂ)) (hDp:Dp.det=(‖Dp.det‖:ℂ))
    (hNZ:D.det≠0):
    Dp.det=D.det ∧ A.det=B.det := by
  have he:=congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul] at he
  have hn:=congrArg norm he
  simp only [norm_mul,hA,hB,mul_one,one_mul] at hn
  have hd:Dp.det=D.det:=by rw [hDp,hD,hn]
  rw [hd,mul_comm D.det A.det] at he
  exact ⟨hd,(mul_right_cancel₀ hNZ he).symm⟩

theorem originalReadingFramePhase944 (A B D Dp:Matrix I I ℂ)
    (h:B*Dp=D*A)
    (hA:‖A.det‖=1) (hB:‖B.det‖=1)
    (hD:D.det=(‖D.det‖:ℂ)) (hDp:Dp.det=(‖Dp.det‖:ℂ))
    (hNZ:D.det≠0):
    conj B.det*A.det=1 := by
  have hAB: A.det=B.det:=(originalReadingFrameDet944 A B D Dp h hA hB hD hDp hNZ).2
  rw [hAB,mul_comm,Complex.mul_conj]
  have hn:Complex.normSq B.det=1:=by rw [←Complex.sq_norm,hB,one_pow]
  rw [hn,Complex.ofReal_one]

/-- Canonically paired missing-column unitary with positive
quaternionic sign has determinant one. -/
theorem originalMissingFrameDet944 (A:Matrix I I ℂ)
    (hA:‖A.det‖=1) (hSign:A.det=(‖A.det‖:ℂ)):
    A.det=1 := by rw [hSign,hA,Complex.ofReal_one]

#print axioms originalReadingFrameDet944
#print axioms originalReadingFramePhase944
#print axioms originalMissingFrameDet944
end
end XuGap
