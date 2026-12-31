import HeldChart.Vector

/-! The three vector components determine a link with positive real part. This fixes the sheet used by the logarithm. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

theorem adjoint (U : SU2) : (fundamental U).adjugate = (fundamental U)ᴴ := by
  have d : (fundamental U).det = 1 := U.property
  have h : fundamental U * (fundamental U)ᴴ = 1 := U.val.property.2
  calc
    _ = (fundamental U).adjugate * (fundamental U * (fundamental U)ᴴ) := by rw [h,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,d,one_smul,one_mul]

theorem sphere (U : SU2) :
    (fundamental U 0 0).re^2 + (fundamental U 0 0).im^2 +
      ((fundamental U 0 1).re^2 + (fundamental U 0 1).im^2) = 1 := by
  have h : fundamental U * (fundamental U)ᴴ = 1 := U.val.property.2
  have c := congrArg (fun A : Mat2 => (A 0 0).re) h
  simpa [Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,sq] using c

theorem north {U V : SU2} (hu : 0 < (fundamental U 0 0).re)
    (hv : 0 < (fundamental V 0 0).re)
    (e : vector (fundamental U) = vector (fundamental V)) : U = V := by
  have e₁ : fundamental U 0 1 = fundamental V 0 1 := Complex.ext (congrFun e 1) (congrFun e 0)
  have e₂ : (fundamental U 0 0).im = (fundamental V 0 0).im := congrFun e 2
  have a := sphere U
  rw [e₁,e₂] at a
  have e₀ : fundamental U 0 0 = fundamental V 0 0 :=
    Complex.ext (by nlinarith [sphere V]) e₂
  have m (W : SU2) := adjoint W
  simp only [Matrix.adjugate_fin_two] at m
  have h (W : SU2) (i j : Fin 2) := congrFun (congrFun (m W) i) j
  have d (W : SU2) : fundamental W 1 1 = star (fundamental W 0 0) := h W 0 0
  have c (W : SU2) : -fundamental W 1 0 = star (fundamental W 0 1) := h W 1 0
  apply ActualSU2HaarU01.mat_injective
  change fundamental U = fundamental V
  ext i j : 2
  fin_cases i <;> fin_cases j
  · exact e₀
  · exact e₁
  · exact neg_injective ((c U).trans ((congrArg star e₁).trans (c V).symm))
  · exact (d U).trans ((congrArg star e₀).trans (d V).symm)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.adjoint
#print axioms XuGap.HeldChart.sphere
#print axioms XuGap.HeldChart.north
