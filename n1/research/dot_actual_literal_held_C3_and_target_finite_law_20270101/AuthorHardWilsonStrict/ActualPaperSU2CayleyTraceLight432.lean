import ActualPaperSU2ConjugationInnerLight432
namespace Paper
open Matrix
noncomputable section
set_option maxHeartbeats 2000000

def actualPaperCayley432(t:ℝ):ℂ := Complex.mk ((1-t^2)/(1+t^2)) ((2*t)/(1+t^2))
theorem actualPaperCayleyUnit432(t:ℝ) : actualPaperCayley432 t * star (actualPaperCayley432 t)=1 := by
  have hn : 1+t^2≠0 := by positivity
  apply Complex.ext <;> simp [actualPaperCayley432,Complex.mul_re,Complex.mul_im] <;> field_simp <;> ring

def actualPaperCayleyMatrix432(t:ℝ):Matrix (Fin 2) (Fin 2) ℂ :=
  !![actualPaperCayley432 t,0;0,star (actualPaperCayley432 t)]
theorem actualPaperCayleyMatrixMember432(t:ℝ):actualPaperCayleyMatrix432 t∈Matrix.specialUnitaryGroup (Fin 2) ℂ:=by
  apply mem_specialUnitaryGroup_iff.mpr
  have h : actualPaperCayley432 t * (starRingEnd ℂ) (actualPaperCayley432 t)=1 := actualPaperCayleyUnit432 t
  have h' : (starRingEnd ℂ) (actualPaperCayley432 t)*actualPaperCayley432 t=1:=by rw [mul_comm,h]
  constructor
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [actualPaperCayleyMatrix432,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,h,h']
  · simp [actualPaperCayleyMatrix432,Matrix.det_fin_two,h]

def actualPaperCayleyGroup432(t:ℝ):YM.CF.SU.E :=
  actualPortSU2MatrixEquiv432.symm ⟨actualPaperCayleyMatrix432 t,actualPaperCayleyMatrixMember432 t⟩
theorem actualPaperCayleyGroupFund432(t:ℝ) : YM.CF.SU.fund (actualPaperCayleyGroup432 t)=actualPaperCayleyMatrix432 t:=rfl
private theorem starAdj (u:YM.CF.SU.E) :
    star (YM.CF.SU.fund u)=adjugate (YM.CF.SU.fund u) := by
  rw [← mul_one (star (YM.CF.SU.fund u)),← show YM.CF.SU.fund u*adjugate (YM.CF.SU.fund u)=1 from by
    rw [mul_adjugate,YM.CF.SU.fund_det,one_smul],← mul_assoc,
    (YM.CF.SU.fund_U u).1,one_mul]

theorem actualPaperCayleyTrace432(t τ:ℝ)(u:YM.CF.SU.E)
    (h: (YM.CF.SU.fund (actualPaperCayleyGroup432 t*u)).trace.re=τ) :
    let a:=(YM.CF.SU.fund u 0 0).re
    let b:=(YM.CF.SU.fund u 0 0).im
    (-2*a-τ)*t^2-4*b*t+(2*a-τ)=0 :=by
  have h11 : star (YM.CF.SU.fund u 0 0)=YM.CF.SU.fund u 1 1 := by
    have e:=congrFun (congrFun (starAdj u) (0:Fin 2)) (0:Fin 2)
    simpa [Matrix.star_apply,Matrix.adjugate_fin_two] using e
  rw [YM.CF.SU.fund_mul,actualPaperCayleyGroupFund432,Matrix.trace_fin_two] at h
  simp [actualPaperCayleyMatrix432,Matrix.mul_apply,Fin.sum_univ_two,←h11,actualPaperCayley432,
    Complex.mul_re,Complex.mul_im] at h
  have hn : 1+t^2≠0 := by positivity
  dsimp
  field_simp at h
  linarith only [h]
end
end Paper
#print axioms Paper.actualPaperCayleyUnit432
#print axioms Paper.actualPaperCayleyMatrixMember432
#print axioms Paper.actualPaperCayleyTrace432
