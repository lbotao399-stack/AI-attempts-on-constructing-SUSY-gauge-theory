import YM.CF.Operator.Basic
/-! Pure exact charge/cut algebra. The same idempotent cut B and
C=J(B−(1−B)) imply C(1−B)=(C−J)/2 without a physical index
or separate phase. -/
namespace Paper
open YM YM.CF Matrix
noncomputable section
set_option maxHeartbeats 650000
variable {n:Type*}[Fintype n][DecidableEq n]
theorem actualPortHeatCutChargeBase432(B J C:Op n)(hB:B*B=B)
    (hC:J*(B-(1-B))=C):
    C*(1-B)=(1/2:ℝ) • (C-J):=by
  have hG:(B-(1-B))*(B-(1-B))=1:=by
    calc
      _=4•(B*B)-4•B+1:=by noncomm_ring
      _=1:=by rw [hB,sub_self,zero_add]
  have hCG:C*(B-(1-B))=J:=by rw [←hC,mul_assoc,hG,mul_one]
  have h1:C=C*B+C*(1-B):=by noncomm_ring
  have h2:J=C*B-C*(1-B):=by rw [←hCG,mul_sub]
  have hdiff:C-J=C*(1-B)+C*(1-B):=by
    calc
      _=(C*B+C*(1-B))-(C*B-C*(1-B)):=by rw [←h1,←h2]
      _=_:=by abel
  rw [hdiff,←two_smul ℝ,smul_smul]
  norm_num

end
end Paper
#print axioms Paper.actualPortHeatCutChargeBase432
