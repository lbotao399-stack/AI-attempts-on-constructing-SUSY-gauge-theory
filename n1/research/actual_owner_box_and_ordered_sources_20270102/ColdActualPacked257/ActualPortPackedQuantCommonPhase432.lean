import ActualPortPackedPairPhase432
import YM.CF.Fock.Snow
/-! The original negative-pair packed reference and heat ket are
transported by ONE common i phase. Every marked operator is conjugated
by that same Fock unitary; this is an identity of undivided native
readouts (not an independent per-configuration or per-word phase). -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortPackedQuantCommonPhase432(P J A:Op n)(M:FC n):
    star (inner ℂ (filled P (-J)) (acts M (acts (quant A) (pairWave (-J))))) =
    star (inner ℂ (filled P J) (acts (twist (quantU (actualPortPackedPhase432 (n:=n))) M)
      (acts (quant A) (pairWave J)))):=by
  let V:=actualPortPackedPhase432 (n:=n)
  let Q:=quantU V
  have hQ:acts Q.val (pairWave (-J))=pairWave J:=by
    change acts (quant V.val) (pairWave (-J))=pairWave J
    rw [pair_cov]
    exact congrArg pairWave (actualPortPackedPhasePair432 J)
  have hK:twist Q (quant A)=quant A:=by
    unfold Q
    rw [←quant_twist,actualPortPackedPhaseTwist432]
  have hR:acts Q.val (filled P (-J))=filled P J:=actualPortPackedPhaseFilled432 P J
  congr 1
  rw [←act_unit_inner Q, hR,swivel Q M,swivel Q (quant A),hK,hQ]
end
end Paper
#print axioms Paper.actualPortPackedQuantCommonPhase432
