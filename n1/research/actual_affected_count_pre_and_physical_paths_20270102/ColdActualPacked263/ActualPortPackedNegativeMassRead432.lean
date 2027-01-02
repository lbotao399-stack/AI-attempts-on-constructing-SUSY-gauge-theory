import ActualPortPackedNegativeMark432
import ActualPortPackedMassAnalyticPhase432
/-! Full negative-J packed finite marked centered mass read on the
SAME quant(A) heat ket. The common native phase transports BOTH
reference and arbitrary actual PRE mark, exact analytic mass and
physical Fourier generator. No independent normalized/raw fit. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortPackedNegativeMassRead432(s:Finset n)(J C A:Op n)
    (he:Even (Fintype.card n))(hSupport:∀i j,j∉s→(J*cutM s) i j=0)
    (hJr:cc J=J)(hJ:J*J= -1)(hCross:∀i j,¬(i∈s↔j∈s)→J i j=0)
    (hC:Jᵀ*C*J=C)(hCr:cc C=C)(r:ℂ)(O:actualPortGrass432 n):
    actualPortMarkedNativeFiber432 s (-J) (cutM sᶜ) []*
      star (inner ℂ (filled (cutM sᶜ) (-J))
        (acts (actualPortPackedNegativeMark432 s J hSupport O)
          (acts (exp (star r • actualPortPackedMassB432 s (-J) C))
            (acts (quant A) (pairWave (-J))))))=
      actualPortHeatPackedReader432 s J hSupport (actualPortGrassGaussian432 (r • C)*O)
        (acts (quant A) (pairWave J)):=by
  rw [actualPortHeatPackedAnalyticMassReader432 s J C hSupport hJr,
    actualPortPackedReferenceCommonPhase432 s J (cutM sᶜ) he]
  unfold actualPortHeatPackedReader432
  let M:=actualPortPackedNegativeMark432 s J hSupport O
  let E:=exp (star r • actualPortPackedMassB432 s (-J) C)
  have h:=actualPortPackedQuantCommonPhase432 (cutM sᶜ) J A (M*E)
  rw [act_mul,map_mul,act_mul] at h
  unfold M E at h
  rw [actualPortPackedNegativeMarkPhase432,actualPortPackedMassAnalyticPhase432 s J C hJ hCross hC hCr] at h
  exact congrArg (fun z:ℂ=>actualPortMarkedNativeFiber432 s J (cutM sᶜ) []*z) h
end
end Paper
#print axioms Paper.actualPortPackedNegativeMassRead432
