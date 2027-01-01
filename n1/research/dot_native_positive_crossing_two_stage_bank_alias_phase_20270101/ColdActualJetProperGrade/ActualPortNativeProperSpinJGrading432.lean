import YM.CF.Scroll.Chalk
/-! Actual proper spin part preserves the real target charge form
spinJ*grading using original JetS.justice and proper grading.
This is the charge needed by ordinary and heat Grassmann weights,
not the opposite chirality sign of a single mirror. -/
namespace Paper
open YM YM.CF YM.CF.Scroll YM.CF.Fock Matrix
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 550000

theorem actualPortNativeProperSpinJGrading432(s:YM.Signed)(S:UNI SpinIdx)(h:JetS s false false S):
    S.val*(spinJ*grading)*S.valᵀ=spinJ*grading:=by
  have hg:twist S grading=grading:=by simpa [sings,windX,hush] using h.grade
  have hcomm:S.val*grading=grading*S.val:=by
    have hh:=congrArg (fun A:Op SpinIdx=>A*S.val) hg
    rw [twist_formula,mul_assoc (S.val*grading),S.property.1,mul_one] at hh
    exact hh
  have hcc:cc S.val*grading=grading*cc S.val:=by
    have hh:=congrArg cc hcomm
    rw [cc_mul,cc_mul,show cc grading=grading from by ext i j;fin_cases i <;> fin_cases j <;> simp [cc,grading]] at hh
    exact hh
  have hunit:cc S.val*S.valᵀ=1:=by
    rw [show S.valᵀ=star (ccU S).val by ext; simp [ccU]]
    exact (ccU S).property.2
  calc
    _=(S.val*spinJ)*grading*S.valᵀ:=by noncomm_ring
    _=spinJ*(cc S.val*grading)*S.valᵀ:=by rw [h.justice]; noncomm_ring
    _=spinJ*(grading*cc S.val)*S.valᵀ:=by rw [hcc]
    _=spinJ*grading*(cc S.val*S.valᵀ):=by noncomm_ring
    _=_:=by rw [hunit,mul_one]
end
end Paper
#print axioms Paper.actualPortNativeProperSpinJGrading432
