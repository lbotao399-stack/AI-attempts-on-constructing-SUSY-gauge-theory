import ActualPortNativeChiralCharge432
import ActualPortGrassmannOrientation432
import YM.CF.Fock.Reap

/-! Nonzero reference Berezin constant for the actual target light
charge matrix. The physical interacting Pfaffian is never assumed
nonzero configuration-by-configuration. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice YM.CF.Fock Matrix Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1800000

theorem actualPortTargetChargeSkew432:
    actualPortTargetChargeLight432ᵀ= -actualPortTargetChargeLight432 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [actualPortTargetChargeLight432]

theorem actualPortTargetChargeUnitary432:
    actualPortTargetChargeLight432∈ unitary (Op SpinIdx) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [actualPortTargetChargeLight432,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]

theorem actualPortTargetSpinChargeSkew432 (N:Side):
    (spin N (Fin 3) actualPortTargetChargeLight432)ᵀ=
    -(spin N (Fin 3) actualPortTargetChargeLight432) := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  by_cases h:x=y
  · subst y
    have hs:=congrFun (congrFun actualPortTargetChargeSkew432 s) t
    change actualPortTargetChargeLight432 t s= -actualPortTargetChargeLight432 s t at hs
    by_cases hab:a=b
    · subst b; simp [spin,jump_apply,hs]
    · simp [spin,jump_apply,hab,Ne.symm hab]
  · simp [spin,jump_apply,h,Ne.symm h]

theorem actualPortTargetSpinChargeUnitary432 (N:Side):
    spin N (Fin 3) actualPortTargetChargeLight432 ∈ unitary (Op (Tx N (Fin 3))) := by
  unfold spin
  exact jump_unitary _ _ (fun x=>Matrix.kronecker_mem_unitary actualPortTargetChargeUnitary432 (one_mem _))

theorem actualPortReferenceUnitaryNonzero432 {n:Type*}[Fintype n][LinearOrder n]
    (A:Op n)(hU:A∈unitary (Op n))(hS:Aᵀ= -A):
    actualPortBerezinLight432 (actualPortGrassGaussian432 A)≠0 := by
  have hc:cutM (univ:Finset n)= (1:Op n):=by
    ext i j;simp [cutM,Matrix.diagonal_apply,Matrix.one_apply]
  have hm:Commute (cutM (univ:Finset n)) A:=by
    rw [hc];exact Commute.one_left A
  have hf:‖pf A univ‖=1:=pf_unit univ ⟨A,hU⟩ hS hm
  intro hz
  have hp:pf A univ=0:=by
    rw [pf,actualPortFockGaussianTop432,hz,mul_zero]
  rw [hp,norm_zero] at hf
  exact zero_ne_one hf

theorem actualPortTargetReferenceNonzero432 (N:Side)[LinearOrder (Tx N (Fin 3))]:
    actualPortBerezinLight432 (actualPortGrassGaussian432
      (spin N (Fin 3) actualPortTargetChargeLight432))≠0 :=by
  apply actualPortReferenceUnitaryNonzero432
  · constructor
    · ext i j
      have h:=congrFun (congrFun (actualPortTargetSpinChargeUnitary432 N).1 i) j
      by_cases hij:i=j
      · simpa only [Matrix.one_apply,if_pos hij] using h
      · simpa only [Matrix.one_apply,if_neg hij] using h
    · ext i j
      have h:=congrFun (congrFun (actualPortTargetSpinChargeUnitary432 N).2 i) j
      by_cases hij:i=j
      · simpa only [Matrix.one_apply,if_pos hij] using h
      · simpa only [Matrix.one_apply,if_neg hij] using h
  · exact actualPortTargetSpinChargeSkew432 N

end
end Paper
#print axioms Paper.actualPortTargetSpinChargeSkew432
#print axioms Paper.actualPortTargetSpinChargeUnitary432
#print axioms Paper.actualPortReferenceUnitaryNonzero432
#print axioms Paper.actualPortTargetReferenceNonzero432
