import ActualPortEmuUndoubledSourceOperator432
/-! Whole actual weighted old FC test equals the direct local physical
PRE CAR operator, not merely a vacuum beam. Common anchor and path
factors cancel in the exact algebra. Gauge dependence remains in the
literal local strength coefficients and prescribed mixing Z only. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortPhysicalPreCARTest432(X:Sheen m B)(U:Skin m B)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):FC (Single (CSide m B)):=
  let N:=CSide m B
  let O:=actualPortPhysicalToOriginalSigma432 N
    (actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 U) Z w)
  cc (actualPortNativeReaderAlg432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ)
    (actualPortOriginalMarkedRightSupport432 X) O)

theorem actualPortEmuDressedActualLocalOperator432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w U=
      (star ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod)*star (actualPortEmuReaderScale432 o R w)) •
        actualPortPhysicalPreCARTest432 X U Z w:=by
  let N:=CSide m B
  let s:=(Tset N)ᶜ
  let C:=postC X
  let J:=C*cutM s
  let z:Site N×ActualPortFieldLight432→Cover:=fun a=>actualPortEmuCanonicalCover432 o a.1
  let scale:=actualPortEmuReaderScale432 o R w
  let O:=actualPortPhysicalToOriginalSigma432 N
    (actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 U) Z w)
  let terms:=actualPortEmuReaderTerms432 X o U t R ord Z w
  have hc:Cᵀ= -C:=starC (hook X ∘ node) (fun i=>hookN X (node i))
  have hCr:cc C=C:=actualPortPostCReal432 N X
  have hU0:C*star C=1:=(LxxX X).2
  have hB:Commute (cutM sᶜ) C:=by unfold s;rw [compl_compl];exact stoneQ X
  have hB0:=actualPortMarkedComplementCommute432 s C hB
  obtain ⟨hJ,hSq,hLeft,hRight⟩:=actualPortMarkedChargeFourierData432 s C hc hCr hU0 hB0
  have hJr:cc J=J:=by unfold J;rw [cc_mul,hCr,cut_real]
  have hcut:cutM sᶜ=tickA N:=by unfold s;rw [compl_compl,←touchP]
  have hmap:(w.map fun a=>(o+wrap N (z a),a.2))=w:=by
    induction w with
    | nil=>rfl
    | cons a l ih=>
      simp [z,ih]
      exact Prod.ext (actualPortEmuCanonicalEndpoint432 o a.1) rfl
  have he:=actualPortEmuPhysicalPreWholeTermsEval432 X o U t R z ord Prod.snd Z w
  have hw:=actualPortEmuPhysicalPreWholeWord432 X o U t R hR z ord Prod.snd Z hZ w
  change (w.map fun i=>∑g,Z i.2 g • actualPortPhysicalPreDressedField432 X o U t R (z i) (ord i) g).prod=
    (w.map fun a=>actualPortEmuPreFieldScale432 o (z a) R a.2).prod •
      actualPortPhysicalToOriginalSigma432 N
        (actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 U) Z (w.map fun a=>(o+wrap N (z a),a.2))) at hw
  rw [hmap] at hw
  change _=scale•O at hw
  change actualPortEmuPrefixWordEval432 J o U t R terms=
    ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
      (w.map fun i=>∑g,Z i.2 g • actualPortPhysicalPreDressedField432 X o U t R (z i) (ord i) g).prod at he
  rw [hw,map_smul] at he
  have hsingle:actualPortEmuUndoubledWordEval432 J o U t R terms=scale•O:=by
    apply actualPortSigmaEmbInjective432
    rw [actualPortEmuUndoubledEvalEmb432,map_smul]
    exact he
  have htest:=actualPortEmuUndoubledEvalOperator432 s J hJ hJr hSq (actualPortOriginalMarkedRightSupport432 X) hcut o U t R terms
  rw [hsingle,map_smul,cc_smul] at htest
  unfold actualPortEmuDressedEvaluatedTest432 actualPortPhysicalPreCARTest432
  change star ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod) •
    actualPortEmuDressedTestTerms432 o U t R terms=(star ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod)*star scale) •
    cc (actualPortNativeReaderAlg432 s J (actualPortOriginalMarkedRightSupport432 X) O)
  rw [←htest,smul_smul]
end
end Paper
#print axioms Paper.actualPortEmuDressedActualLocalOperator432
