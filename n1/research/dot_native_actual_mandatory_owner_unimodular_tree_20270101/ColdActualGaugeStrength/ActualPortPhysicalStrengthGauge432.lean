import ActualPortMarkedStrength432
import ActualPortAdjointColorHom432
/-! Actual physical raw strength transforms in the same literal real
Pauli representation as the native Majorana color intertwiner. The basic
Pauli expansion and reality proof are exact adaptations of Paper.Step01. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPortPauliExpand432 (Y : Matrix (Fin 2) (Fin 2) ℂ) (h : trace Y=0) :
    ∑ a, ((1/2) * trace (actualPortTargetPauli432 a * Y)) • actualPortTargetPauli432 a=Y := by
  have e : Y 1 1=-Y 0 0 := by rw [trace_fin_two] at h; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [actualPortTargetPauli432,Fin.sum_univ_three,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,e] <;> ring_nf <;>
    simp <;> ring
theorem actualPortPauliTraceless432 (b : Fin 3) : trace (actualPortTargetPauli432 b)=0 := by
  fin_cases b <;> simp [actualPortTargetPauli432,trace_fin_two]
theorem actualPortPauliStar432 (a : Fin 3) : star (actualPortTargetPauli432 a)=actualPortTargetPauli432 a := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [actualPortTargetPauli432]
theorem actualPortAdjointSpec432 (g : TargetMatrixSU2) (b : Fin 3) :
    ∑ a, actualPortTargetAdjoint432 g a b • actualPortTargetPauli432 a=g.val*actualPortTargetPauli432 b*star g.val := by
  apply actualPortPauliExpand432
  have h:= (mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp g.property).1)
  rw [trace_mul_comm,← mul_assoc,h,one_mul,actualPortPauliTraceless432]
theorem actualPortAdjointReal432 (g : TargetMatrixSU2) (a b : Fin 3) :
    star (actualPortTargetAdjoint432 g a b)=actualPortTargetAdjoint432 g a b := by
  change star ((1/2:ℂ)*trace (actualPortTargetPauli432 a*(g.val*actualPortTargetPauli432 b*star g.val)))=_
  rw [star_mul',← trace_conjTranspose]
  have : (actualPortTargetPauli432 a*(g.val*actualPortTargetPauli432 b*star g.val))ᴴ=
      (g.val*actualPortTargetPauli432 b*star g.val)*actualPortTargetPauli432 a := by
    simp only [← star_eq_conjTranspose,star_mul,star_star,actualPortPauliStar432,mul_assoc]
  rw [this,trace_mul_comm]; simp [actualPortTargetAdjoint432]
theorem actualPortAdjointInvTranspose432 (g : YM.CF.SU.E) (a b : Fin 3) :
    actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 g⁻¹) a b=
      actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 g) b a := by
  unfold actualPortTargetAdjoint432
  simp only [Matrix.of_apply,actualPortSU2MatrixValue432,YM.CF.SU.fund_inv,star_star]
  congr 1
  rw [trace_mul_comm,show star (YM.CF.SU.fund g)*actualPortTargetPauli432 b*YM.CF.SU.fund g*actualPortTargetPauli432 a=
    star (YM.CF.SU.fund g)*(actualPortTargetPauli432 b*YM.CF.SU.fund g*actualPortTargetPauli432 a) by simp only [mul_assoc],trace_mul_comm]
  simp only [mul_assoc]

theorem actualPortNativePhysicalStrengthGauge432 {N:Side}(U:Bkg (More N))(g:Site (More N)→YM.CF.SU.E)
    (x:Site N)(rho sigma:Fin 4)(a:Fin 3):
    actualPortNativeStrengthPauli432 (gauge g U) x rho sigma a=
      ∑ b:Fin 3,actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 (g (node x))) a b *
        actualPortNativeStrengthPauli432 U x rho sigma b:=by
  let q:=g (node x)
  let M:=YM.CF.SU.fund (travel U (node x) (square rho sigma))
  have hstop:stop (node x) (square rho sigma)=node x:=by
    simp only [square,stop,Step.vec_pos,Step.vec_neg]
    abel
  unfold actualPortNativeStrengthPauli432
  rw [travel_gauge,hstop,YM.CF.SU.fund_mul,YM.CF.SU.fund_mul,YM.CF.SU.fund_inv]
  change trace (actualPortTargetPauli432 a*(YM.CF.SU.fund q*M*star (YM.CF.SU.fund q)))/(2*Complex.I)=_
  have hs:star (YM.CF.SU.fund q)*actualPortTargetPauli432 a*YM.CF.SU.fund q=
    ∑ b:Fin 3,actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 q) a b • actualPortTargetPauli432 b:=by
    have h:=actualPortAdjointSpec432 (actualPortSU2MatrixEquiv432 q⁻¹) a
    simp only [actualPortSU2MatrixValue432,YM.CF.SU.fund_inv,star_star,actualPortAdjointInvTranspose432] at h
    exact h.symm
  have ht:trace (actualPortTargetPauli432 a*(YM.CF.SU.fund q*M*star (YM.CF.SU.fund q)))=
      trace ((star (YM.CF.SU.fund q)*actualPortTargetPauli432 a*YM.CF.SU.fund q)*M):=by
    rw [show actualPortTargetPauli432 a*(YM.CF.SU.fund q*M*star (YM.CF.SU.fund q))=
      (actualPortTargetPauli432 a*YM.CF.SU.fund q*M)*star (YM.CF.SU.fund q) by simp only [mul_assoc],
      trace_mul_comm];simp only [mul_assoc]
  rw [ht,hs,Finset.sum_mul,Matrix.trace_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  exact mul_div_assoc .. 
end
end Paper
#print axioms Paper.actualPortPauliExpand432
#print axioms Paper.actualPortAdjointSpec432
#print axioms Paper.actualPortAdjointReal432
#print axioms Paper.actualPortAdjointInvTranspose432
#print axioms Paper.actualPortNativePhysicalStrengthGauge432
