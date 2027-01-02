import ActualPortPackedQuantCommonPhase432
/-! One common actual quantized unitary transforms the reference, heat
ket and native Fock mark, under exact P/J/H identities. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortPackedBasisReadCore432(P J K H H':Op n)(A:UNI n)(M:FC n)
    (hP:twist A P=P)(hPair:congrC A J=K)(hH:twist A H=H'):
    star (inner ℂ (filled P J) (acts M (acts (quant H) (pairWave J))))=
      star (inner ℂ (filled P K) (acts (twist (quantU A) M)
        (acts (quant H') (pairWave K)))):=by
  let Q:=quantU A
  have hQ:acts Q.val (pairWave J)=pairWave K:=by
    change acts (quant A.val) (pairWave J)=_
    rw [pair_cov]
    exact congrArg pairWave hPair
  have hr:acts Q.val (filled P J)=filled P K:=by
    rw [←filled_twist,hP,hPair]
  have hK:twist Q (quant H)=quant H':=by rw [←quant_twist,hH]
  congr 1
  rw [←act_unit_inner Q,hr,swivel Q M,swivel Q (quant H),hK,hQ]
end
end Paper
#print axioms Paper.actualPortPackedBasisReadCore432
