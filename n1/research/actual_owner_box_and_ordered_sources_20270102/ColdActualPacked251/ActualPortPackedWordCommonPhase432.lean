import ActualPortPackedPairPhase432
/-! Literal ordered packed X word uses one single common phase.
Every generator contributes -i; all repeated generators and orders
are retained, with no independent word normalization. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 600000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortPackedWordCommonPhase432(s:Finset n)(J:Op n)(L:List n):
  twist (quantU (actualPortPackedPhase432 (n:=n)))
    ((L.map (actualPortPackedX432 s (-J))).prod)=
    (-Complex.I)^L.length • ((L.map (actualPortPackedX432 s J)).prod):=by
  induction L with
  | nil=>simp
  | cons i L ih=>
    simp only [List.map_cons,List.prod_cons,List.length_cons,map_mul,actualPortPackedPhaseX432,ih,
      smul_mul_smul_comm,pow_succ]
    rw [mul_comm (-Complex.I)]
end
end Paper
#print axioms Paper.actualPortPackedWordCommonPhase432
