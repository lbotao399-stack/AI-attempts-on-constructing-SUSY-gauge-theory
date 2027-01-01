import ActualPortNativeChiralCharge432
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 700000
theorem actualPortTargetSpinJRealityOnly432(N:Side):
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    cc J=J ∧ Jᵀ= -J ∧ J*J= -1:=by
  intro J
  have hr:cc spinJ=spinJ:=by ext i j;fin_cases i <;> fin_cases j <;> simp [spinJ]
  have hs:spinJᵀ= -spinJ:=by ext i j;fin_cases i <;> fin_cases j <;> simp [spinJ]
  have hq:spinJ*spinJ= -1:=by ext i j;fin_cases i <;> fin_cases j <;>
    simp [spinJ,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  constructor
  · unfold J spin
    rw [jump_cc]
    congr 1
    funext x
    rw [op_cc_kron,hr,cc_one]
  · constructor
    · unfold J
      ext ⟨x,i,a⟩ ⟨y,j,b⟩
      by_cases h:x=y
      · subst y
        have hh:=congrFun (congrFun hs i) j
        change spinJ j i= -spinJ i j at hh
        by_cases hab:a=b
        · subst b; simp [spin,jump_apply,hh]
        · simp [spin,jump_apply,hab,Ne.symm hab]
      · simp [spin,jump_apply,h,Ne.symm h]
    · unfold J
      rw [spin_mul,hq,spin_neg,spin_one]

end
end Paper
#print axioms Paper.actualPortTargetSpinJRealityOnly432
