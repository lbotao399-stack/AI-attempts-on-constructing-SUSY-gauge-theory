import ActualPortEmuMatterPair432
/-! Exact single-leg color source inversion; useful for a local
strength coefficient attached to an original dressed gluino source.
The actual inverse transporter is explicit and no gain division occurs. -/
namespace Paper
open YM YM.CF YM.CF.SU YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 700000
variable {A:Type*}[AddCommMonoid A][Module ℂ A]

theorem actualPortEmuColorUndo432(M V:Op Slot)(h:M*V=1)(f:Slot→ℂ)(X:Slot→A):
    ∑ c,(∑ i,V c i*f i) • (∑ j,M j c•X j)=∑i,f i•X i:=by
  calc
    _=∑ c,∑ i,∑ j,((M j c*V c i)*f i) • X j:=by
      simp_rw [Finset.sum_smul,Finset.smul_sum,smul_smul]
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      congr 1
      ring
    _=∑ i,∑ c,∑ j,((M j c*V c i)*f i) • X j:=by rw [sum_comm]
    _=∑ i,∑ j,∑ c,((M j c*V c i)*f i) • X j:=by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _=∑ j,∑ i,∑ c,((M j c*V c i)*f i) • X j:=by rw [sum_comm]
    _=∑ j,∑ i,((M*V) j i*f i) • X j:=by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      rw [←Finset.sum_smul,←Finset.sum_mul,←Matrix.mul_apply]
    _=_:=by
      rw [h]
      simp [Matrix.one_apply,ite_mul,ite_smul]

theorem actualPortEmuMatterColorUndo432(g:E)(f:Slot→ℂ)(X:Slot→A):
    ∑ c,(∑ i,star (matter g).val c i*f i) • (∑ j,(matter g).val j c•X j)=∑i,f i•X i:=
  actualPortEmuColorUndo432 _ _ (matter g).property.2 f X

theorem actualPortEmuConjugateMatterColorUndo432(g:E)(f:Slot→ℂ)(X:Slot→A):
    ∑ c,(∑ i,cc (star (matter g).val) c i*f i) • (∑ j,star ((matter g).val j c)•X j)=∑i,f i•X i:=by
  have h:=congrArg cc (matter g).property.2
  rw [cc_mul,cc_one] at h
  exact actualPortEmuColorUndo432 _ _ h f X
end
end Paper
#print axioms Paper.actualPortEmuColorUndo432
#print axioms Paper.actualPortEmuMatterColorUndo432
#print axioms Paper.actualPortEmuConjugateMatterColorUndo432
