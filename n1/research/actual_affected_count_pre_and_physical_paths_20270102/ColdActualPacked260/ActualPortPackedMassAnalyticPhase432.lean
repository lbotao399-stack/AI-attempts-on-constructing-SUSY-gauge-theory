import ActualPortPackedMassFourier432
import ActualPortNativeReaderGaussian432
import YM.CF.Fock.Glacier
/-! The one common packed i phase sends the analytic original
negative-J mass exponential to the actual PRE reader mass
exponential. Reality of the physical charge is explicit. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortPackedMassAnalyticPhase432(s:Finset n)(J A:Op n)
    (hJ:J*J= -1)(hCross:∀i j,¬(i∈s↔j∈s)→J i j=0)
    (hA:Jᵀ*A*J=A)(hAr:cc A=A)(r:ℂ):
    twist (quantU (actualPortPackedPhase432 (n:=n)))
      (exp (r • actualPortPackedMassB432 s (-J) A))=
      exp (r • actualPortNativeReaderMassForm432 s (J*cutM s) A):=by
  rw [breeze_exp,twist_scalar,actualPortPackedMassFourier432 s J A hJ hCross hA]
  unfold actualPortNativeReaderMassForm432
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h:=congrFun (congrFun hAr i) j
  have he:star (A i j)=A i j:=h
  rw [he]
end
end Paper
#print axioms Paper.actualPortPackedMassAnalyticPhase432
