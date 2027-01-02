import ActualPortOriginalCenteredMassGenerator432
import ActualPortPackedMassFourier432
/-! Actual original Single charge and complement: the packed negative
pair convention, transported by the common phase, is the same actual
native PRE mass generator with real original charge and exact grading.
No identification of distinct heat states or periods. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 1400000
variable {B m:Side}

theorem actualPortOriginalPackedMassPhase432(X:Sheen m B)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]:
    let N:=CSide m B
    let s:Finset (Single N):=(Tset N)ᶜ
    let J:=postC X
    let A:=J*(tickA N-((1:Op (Single N))-tickA N))
    twist (quantU (actualPortPackedPhase432 (n:=Single N))) (actualPortPackedMassB432 s (-J) A)=
      actualPortOriginalCenteredMassGenerator432 X:=by
  intro N s J A
  have hsk:Jᵀ= -J:=starC (hook X ∘ node) (fun i=>hookN X (node i))
  have hr:cc J=J:=actualPortPostCReal432 N X
  have hu:J*star J=1:=(LxxX X).2
  have hstar:star J= -J:=by
    have h:star J=(cc J)ᵀ:=by ext i j;rfl
    rw [h,hr,hsk]
  rw [hstar,mul_neg] at hu
  have h2:J*J= -(1:Op (Single N)):=by
    have h:=congrArg Neg.neg hu
    simpa using h
  have hP:Commute (cutM sᶜ) J:=by unfold s;rw [compl_compl];exact stoneQ X
  have hQ:Commute (cutM s) J:=actualPortMarkedComplementCommute432 s J hP
  have hCross:∀i j,¬(i∈s↔j∈s)→J i j=0:=by
    intro i j h
    have hh:=congrFun (congrFun hQ.eq i) j
    rw [cutM,Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
    by_cases hi:i∈s <;> by_cases hj:j∈s
    · exact (h (by simp [hi,hj])).elim
    · simpa [hi,hj] using hh
    · simpa [hi,hj] using hh.symm
    · exact (h (by simp [hi,hj])).elim
  have hb:Commute (tickA N) J:=by rw [touchP];exact stoneQ X
  have hA: Jᵀ*A*J=A:=by
    unfold A
    rw [hsk,neg_mul,neg_mul]
    let G:=tickA N-((1:Op (Single N))-tickA N)
    have hg: G*J=J*G:=by
      unfold G
      rw [sub_mul,sub_mul,mul_sub,mul_sub,one_mul,mul_one,hb.eq]
    change -(J*(J*G)*J)=J*G
    calc
      _= -(J*(J*(G*J))):=by noncomm_ring
      _= -(J*(J*(J*G))):=by rw [hg]
      _= -((J*J)*(J*G)):=by noncomm_ring
      _=_:=by rw [h2,neg_mul,one_mul,neg_neg]
  have hreal:cc A=A:=by
    unfold A
    rw [cc_mul,hr,cc_sub,cc_sub,cc_one,touchP,cut_real]
  rw [actualPortPackedMassFourier432 s J A h2 hCross hA]
  unfold actualPortOriginalCenteredMassGenerator432
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hh:=congrFun (congrFun hreal i) j
  have he:star (A i j)=A i j:=hh
  rw [he]
end
end Paper
#print axioms Paper.actualPortOriginalPackedMassPhase432
