import YM.CF.Operator.Gap
import Mathlib.LinearAlgebra.Matrix.Trace
/-! The genuine Wilson Hermitian H has zero trace even on
degenerate very small finite periods. Only its actual Clifford,
spin/translation commuting and selfadjoint structure are used.
This pays the heat scalar product exp(s Tr H/2)=1. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 650000
variable {n:Type*}[Fintype n][DecidableEq n]

theorem actualPortTraceAntiInvolution432(A B:Op n)(hB:B*B=1)(h:B*A= -(A*B)):
    trace A=0:=by
  have ht:trace A= -trace A:=calc
    _=trace (A*(B*B)):=by rw [hB,mul_one]
    _=trace (B*A*B):=by rw [←mul_assoc,trace_mul_comm (A*B) B,←mul_assoc]
    _= -trace A:=by rw [h,neg_mul,mul_assoc,hB,mul_one,trace_neg]
  linear_combination (1/2:ℂ)*ht

theorem actualPortCommuteStarSelfAdjoint432(A B:Op n)(hA:IsSelfAdjoint A)(h:Commute A B):
    Commute A (star B):=by
  have hs:=congrArg star h.eq
  rw [star_mul,star_mul,hA.star_eq] at hs
  exact hs.symm

theorem actualPortWilsonGammaLapCommute432(W:WilsonFrame n)(a i:Fin 4):
    Commute (W.gamma a) (W.lap i):=by
  have ht:W.gamma a*W.T i=W.T i*W.gamma a:=(W.spins a i).eq
  have ht':W.gamma a*star (W.T i)=star (W.T i)*W.gamma a:=
    (actualPortCommuteStarSelfAdjoint432 _ _ (W.gammaSA a) (W.spins a i)).eq
  change W.gamma a*W.lap i=W.lap i*W.gamma a
  unfold WilsonFrame.lap
  simp only [mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,ht,ht']

theorem actualPortWilsonChirDiffCommute432(W:WilsonFrame n)(i:Fin 4):
    Commute W.chir (W.diff i):=by
  have ht:W.chir*W.T i=W.T i*W.chir:=(W.signs i).eq
  have ht':W.chir*star (W.T i)=star (W.T i)*W.chir:=
    (actualPortCommuteStarSelfAdjoint432 _ _ W.chirSA (W.signs i)).eq
  change W.chir*W.diff i=W.diff i*W.chir
  unfold WilsonFrame.diff
  simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,ht,ht']

theorem actualPortWilsonChirTraceZero432(W:WilsonFrame n):trace W.chir=0:=by
  apply actualPortTraceAntiInvolution432 W.chir (W.gamma 0) (W.gammaSq 0)
  rw [W.graded 0,neg_neg]

theorem actualPortWilsonChirLapTraceZero432(W:WilsonFrame n)(i:Fin 4):
    trace (W.chir*W.lap i)=0:=by
  apply actualPortTraceAntiInvolution432 _ (W.gamma 0) (W.gammaSq 0)
  have h:W.gamma 0*W.chir= -(W.chir*W.gamma 0):=by rw [W.graded 0,neg_neg]
  rw [←mul_assoc,h,neg_mul,mul_assoc,(actualPortWilsonGammaLapCommute432 W 0 i).eq,←mul_assoc]

theorem actualPortWilsonChirGammaDiffTraceZero432(W:WilsonFrame n)(i:Fin 4):
    trace (W.chir*W.gamma i*W.diff i)=0:=by
  apply actualPortTraceAntiInvolution432 _ W.chir W.chirSq
  calc
    _=(W.chir*W.chir)*W.gamma i*W.diff i:=by noncomm_ring
    _=W.gamma i*W.diff i:=by rw [W.chirSq,one_mul]
    _= -((W.chir*W.gamma i*W.chir)*W.diff i):=by
      rw [W.graded i,neg_mul,mul_assoc (W.gamma i),W.chirSq,mul_one,neg_mul,neg_neg]
    _= _:=by
      rw [mul_assoc (W.chir*W.gamma i), (actualPortWilsonChirDiffCommute432 W i).eq]
      noncomm_ring

theorem actualPortNativeWilsonHeatTraceZero432(W:WilsonFrame n):trace W.H=0:=by
  unfold WilsonFrame.H WilsonFrame.H0
  simp only [mul_add,mul_neg,mul_one,Finset.mul_sum,trace_add,trace_neg,trace_sum,
    actualPortWilsonChirTraceZero432,neg_zero,zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  unfold WilsonFrame.inc
  rw [mul_add,trace_add,←mul_assoc,actualPortWilsonChirLapTraceZero432,
    actualPortWilsonChirGammaDiffTraceZero432,add_zero]

end
end Paper
#print axioms Paper.actualPortWilsonChirTraceZero432
#print axioms Paper.actualPortNativeWilsonHeatTraceZero432
