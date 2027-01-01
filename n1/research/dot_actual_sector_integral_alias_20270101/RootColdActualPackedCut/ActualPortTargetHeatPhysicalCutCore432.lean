import ActualPortTargetSpinJRealityOnly432
import YM.CF.Fock.Grade
/-! Small exact physical cut geometry: the local grading diagonal and
actual block-preserving spinJ, lifted to the same finite lattice
cut. Separately from the Fock Pfaffian reference theorem. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 850000
def actualPortTargetLowerCutCore432(N:Side):Finset (Tx N (Fin 3)):=
  Finset.univ.filter (fun i : Tx N (Fin 3) => 2 ≤ i.2.1.val)
theorem actualPortTargetLocalGradingDiagonal432:
    grading=Matrix.diagonal (fun i:SpinIdx=>if 2 ≤ i.val then (-1:ℂ) else 1):=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [grading,Matrix.diagonal_apply]
theorem actualPortTargetLocalSpinJCross432(i j:SpinIdx)
    (h:¬(2 ≤ i.val↔2 ≤ j.val)):spinJ i j=0:=by
  fin_cases i <;> fin_cases j <;> simp [spinJ] at h ⊢
theorem actualPortTargetPhysicalCutGradingCore432(N:Side):
    let B:=cutM (actualPortTargetLowerCutCore432 N)ᶜ
    B-(1-B)=spin N (Fin 3) grading:=by
  intro B
  rw [actualPortTargetLocalGradingDiagonal432]
  ext ⟨x,i,a⟩ ⟨y,j,b⟩
  unfold B cutM actualPortTargetLowerCutCore432 spin
  simp only [Matrix.sub_apply,Matrix.diagonal_apply,Finset.mem_compl,Finset.mem_filter,
    Finset.mem_univ,true_and,Matrix.one_apply,jump_apply,Matrix.kronecker_apply]
  by_cases hx:x=y
  · subst y
    by_cases hi:i=j
    · subst j
      by_cases ha:a=b
      · subst b
        by_cases h:2 ≤ i.val <;> simp [h] <;> norm_num
      · simp [ha,Ne.symm ha]
    · simp [hi,Ne.symm hi]
  · simp [hx,Ne.symm hx]
theorem actualPortTargetPhysicalSpinJCrossCore432(N:Side)(i j:Tx N (Fin 3))
    (h:¬(i∈actualPortTargetLowerCutCore432 N↔j∈actualPortTargetLowerCutCore432 N)):
    (spin N (Fin 3) spinJ) i j=0:=by
  rcases i with ⟨x,i,a⟩
  rcases j with ⟨y,j,b⟩
  have hh:¬(2 ≤ i.val↔2 ≤ j.val):=by simpa [actualPortTargetLowerCutCore432] using h
  have h0:=actualPortTargetLocalSpinJCross432 i j hh
  by_cases hx:x=y
  · simp [spin,jump_apply,Matrix.kronecker_apply,hx,h0]
  · simp [spin,jump_apply,hx]
theorem actualPortTargetPhysicalCutCommuteCore432(N:Side):
    Commute (cutM (actualPortTargetLowerCutCore432 N)ᶜ) (spin N (Fin 3) spinJ):=by
  unfold Commute SemiconjBy cutM
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  simp only [Finset.mem_compl]
  by_cases hi:i∈actualPortTargetLowerCutCore432 N <;> by_cases hj:j∈actualPortTargetLowerCutCore432 N
  · simp [hi,hj]
  · rw [actualPortTargetPhysicalSpinJCrossCore432 N i j (by simp [hi,hj])]
    simp
  · rw [actualPortTargetPhysicalSpinJCrossCore432 N i j (by simp [hi,hj])]
    simp
  · simp [hi,hj]
end
end Paper
#print axioms Paper.actualPortTargetPhysicalCutGradingCore432
#print axioms Paper.actualPortTargetPhysicalCutCommuteCore432
