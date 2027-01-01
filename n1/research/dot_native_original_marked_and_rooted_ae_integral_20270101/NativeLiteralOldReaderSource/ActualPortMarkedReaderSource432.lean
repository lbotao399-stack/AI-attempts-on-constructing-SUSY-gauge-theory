import ActualPortMarkedFinalCore432
/-! Exact native chiral source-coordinate conversion for the original
creation/removal convention. Upper source is the conjugate coefficient
vector; lower source is the real constant charge block applied to the
ket. The anti-linear reader then returns precisely create x or
remove (-x), with the old source sign retained. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000

def actualPortMarkedUpperReaderSource432(x:Ket n):n→ℂ:=fun i=>star (x.ofLp i)
def actualPortMarkedLowerReaderSource432(J:Op n)(x:Ket n):n→ℂ:=fun i=>∑q,J i q*x.ofLp q

theorem actualPortMarkedUpperReader432(s:Finset n)(J:Op n)(x:Ket n)
    (hx:∀i∈s,x.ofLp i=0):
    actualPortNativeReaderAnti432 s J (actualPortMarkedUpperReaderSource432 x)=create x:=by
  unfold actualPortNativeReaderAnti432 actualPortMarkedUpperReaderSource432
  rw [create_def]
  apply sum_congr rfl
  intro i hi
  rw [star_star]
  by_cases h:i∈s
  · rw [hx i h,zero_smul,zero_smul]
  · rw [actualPortNativeFourierOp432,if_neg h]

theorem actualPortMarkedLowerReader432(s:Finset n)(J:Op n)(x:Ket n)
    (hJ:Jᵀ= -J)(hJr:cc J=J)(hSq:J*J= -cutM s)(hSupport:∀i r,r∉s→J i r=0)
    (hx:∀i∉s,x.ofLp i=0):
    actualPortNativeReaderAnti432 s J (actualPortMarkedLowerReaderSource432 J x)=remove (-x):=by
  have hreal(i q:n):star (J i q)=J i q:=congrArg (fun A:Op n=>A i q) hJr
  unfold actualPortNativeReaderAnti432 actualPortMarkedLowerReaderSource432
  calc
    _=∑i,∑q,star (x.ofLp q) • (J i q•actualPortNativeFourierOp432 s J i):=by
      apply sum_congr rfl
      intro i hi
      rw [star_sum,Finset.sum_smul]
      apply sum_congr rfl
      intro q hq
      rw [star_mul',hreal,smul_smul]
      congr 1
      ring
    _=∑q,star (x.ofLp q)•(-(∑i,J q i•actualPortNativeFourierOp432 s J i)):=by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      rw [←Finset.smul_sum]
      congr 1
      rw [←Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      rw [skew_swap J hJ i q,neg_smul,neg_neg]
    _=remove (-x):=by
      rw [remove_def]
      apply sum_congr rfl
      intro q hq
      rw [WithLp.ofLp_neg,Pi.neg_apply,star_neg,neg_smul]
      by_cases h:q∈s
      · rw [actualPortNativeLowerReaderInverse432 s J hSq hSupport q h,smul_neg]
      · rw [hx q h,star_zero,zero_smul,zero_smul,neg_zero]
end
end Paper
#print axioms Paper.actualPortMarkedUpperReader432
#print axioms Paper.actualPortMarkedLowerReader432
