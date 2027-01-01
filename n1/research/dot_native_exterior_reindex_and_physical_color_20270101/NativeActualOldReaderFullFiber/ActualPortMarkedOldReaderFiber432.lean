import ActualPortMarkedOldReaderWords432
/-! Exact undivided native source-word fiber after the original old-reader
coordinate rebind. All ranks, all charges and all ordered supported words.
This source does not identify the bare reader label with the rotated sigma. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000

theorem actualPortMarkedOldReaderFiber432(s:Finset n)(C P:Op n)(r:ℕ)
    (hC:Cᵀ= -C)(hCr:cc C=C)(hU:C*star C=1)(hB:Commute (cutM sᶜ) C)
    (hP:IsStarProjection P)(hPC:P*C=C*cc P)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (href:‖pf C sᶜ‖=1)(vs:List (Bool×Ket n))(hv:∀v∈vs,actualPortOldReaderSupported432 s v):
    actualPortMarkedNativeFiberPoly432 s C P (actualPortSigmaLinearWord432
      (vs.map (actualPortOldReaderVector432 (C*cutM s))))=
      actualPortMarkedNativeFiber432 s C (cutM sᶜ) []*star (inner ℂ (filled (cutM sᶜ) C)
        (acts (vs.map actualPortOldReaderOp432).prod (filled P C))):=by
  have hB0:=actualPortMarkedComplementCommute432 s C hB
  obtain ⟨hJ,hSq,hLeft,hRight⟩:=actualPortMarkedChargeFourierData432 s C hC hCr hU hB0
  have hJr:cc (C*cutM s)=C*cutM s:=by rw [cc_mul,hCr,cut_real]
  have h:=actualPortMarkedComplexWords432 s C P r hC hCr hU hB hP hPC hr hcap href []
    (vs.map (actualPortOldReaderVector432 (C*cutM s)))
  rw [actualPortOldReaderWordExact432 s (C*cutM s) hJ hJr hSq hRight vs hv] at h
  simpa [actualPortGrassWord432,actualPortNativeFourierWord432] using h
end
end Paper
#print axioms Paper.actualPortMarkedOldReaderFiber432
