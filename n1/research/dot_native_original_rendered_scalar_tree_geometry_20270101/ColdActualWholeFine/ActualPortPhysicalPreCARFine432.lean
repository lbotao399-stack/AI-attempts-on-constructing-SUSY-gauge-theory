import ActualPortPhysicalPreCARExpansion432
import ActualPortPhysicalNativeFourierFine432
/-! Actual original Reed.Fine physical support and parity of the direct
PRE CAR word. Same native postC cut and exact physical local basis,
parity-preserving Z, and literal ordered product. This is the Fock
support part of a local test; no gauge covariance is asserted here. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Reed Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortPhysicalCARGen432(X:Sheen m B)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3):FC (Single (CSide m B)):=
  let N:=CSide m B
  cc (actualPortNativeReaderAlg432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ)
    (actualPortOriginalMarkedRightSupport432 X)
    (actualPortPhysicalToOriginalSigma432 N (actualPortGrassGen432 (x,b,a))))

theorem actualPortPhysicalCARGenFine432(X:Sheen m B)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3)
    (t:Finset (Single (CSide m B)))(ht:∀ r : Single (CSide m B), r.1.1 = x → r ∈ t):
    Fine (Tset (CSide m B)) t true (actualPortPhysicalCARGen432 X x b a):=by
  let N:=CSide m B
  have hJ:cc (postC X*cutM (Tset N)ᶜ)=postC X*cutM (Tset N)ᶜ:=by rw [cc_mul,actualPortPostCReal432 N X,cut_real]
  unfold actualPortPhysicalCARGen432
  dsimp only
  rw [actualPortPhysicalSigmaGenerator432]
  simp only [map_sum,map_smul,actualPortCCSum432,cc_smul]
  apply Fine.sumF
  intro c hc
  rw [actualPortNativeReaderAlgAntiGen432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ) (actualPortOriginalMarkedRightSupport432 X) hJ]
  exact (actualPortNativeFourierFine432 X (((x,b),(0,c)):Single N) t ht).scale _

theorem actualPortPhysicalCARLocalFine432(X:Sheen m B)(U:Skin m B)(x:Site (CSide m B))(f:ActualPortFieldLight432)
    (t:Finset (Single (CSide m B)))(ht:∀ r : Single (CSide m B), r.1.1 = x → r ∈ t):
    Fine (Tset (CSide m B)) t (actualPortFieldOdd432 f) (actualPortPhysicalPreCARLocal432 X U x f):=by
  cases f with
  | strength rho sigma b=>
    unfold actualPortPhysicalPreCARLocal432 actualPortPhysicalPreSigmaLocal432 actualPortFieldOdd432
    simp only [actualPortPhysicalSigmaSum432,actualPortPhysicalSigmaSmul432,map_sum,map_smul,actualPortCCSum432,cc_smul]
    apply Fine.sumF
    intro a ha
    exact (actualPortPhysicalCARGenFine432 X x b a t ht).scale _
  | bilinear upper=>
    unfold actualPortPhysicalPreCARLocal432 actualPortPhysicalPreSigmaLocal432 actualPortFieldOdd432
    simp only [actualPortPhysicalSigmaSum432,actualPortPhysicalSigmaSmul432,actualPortPhysicalSigmaMul432,map_sum,map_smul,map_mul,actualPortCCSum432,cc_smul,cc_mul]
    apply Fine.sumF
    intro b hb
    apply Fine.sumF
    intro c hc
    apply Fine.sumF
    intro a ha
    exact ((actualPortPhysicalCARGenFine432 X x b a t ht).grow (actualPortPhysicalCARGenFine432 X x c a t ht)).scale _

theorem actualPortPhysicalCARMixedFine432(X:Sheen m B)(U:Skin m B)(x:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(f:ActualPortFieldLight432)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (t:Finset (Single (CSide m B)))(ht:∀ r : Single (CSide m B), r.1.1 = x → r ∈ t):
    Fine (Tset (CSide m B)) t (actualPortFieldOdd432 f)
      (∑g,star (Z f g) • actualPortPhysicalPreCARLocal432 X U x g):=by
  apply Fine.sumF
  intro g hg
  by_cases h:actualPortFieldOdd432 f=actualPortFieldOdd432 g
  · rw [h]
    exact (actualPortPhysicalCARLocalFine432 X U x g t ht).scale _
  · rw [hZ f g h,star_zero,zero_smul]
    exact Fine.empty _

def actualPortPhysicalWordParity432 {N:Side}:List (Site N×ActualPortFieldLight432)→Bool
  | []=>false
  | a::w=>Bool.xor (actualPortFieldOdd432 a.2) (actualPortPhysicalWordParity432 w)

theorem actualPortPhysicalCARWordFine432(X:Sheen m B)(U:Skin m B)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432))(t:Finset (Single (CSide m B)))
    (ht:∀ a ∈ w, ∀ r : Single (CSide m B), r.1.1 = a.1 → r ∈ t):
    Fine (Tset (CSide m B)) t (actualPortPhysicalWordParity432 w) (actualPortPhysicalPreCARTest432 X U Z w):=by
  induction w with
  | nil=>rw [actualPortPhysicalPreCARTestExpansion432];exact Fine.one
  | cons a w ih=>
    rw [actualPortPhysicalPreCARTestExpansion432,List.map_cons,List.prod_cons,actualPortPhysicalWordParity432]
    have hl:=actualPortPhysicalCARMixedFine432 X U a.1 Z a.2 hZ t (ht a List.mem_cons_self)
    have hr:=ih (fun b hb=>ht b (List.mem_cons_of_mem _ hb))
    rw [actualPortPhysicalPreCARTestExpansion432] at hr
    exact hl.grow hr

theorem actualPortEmuDressedPhysicalFine432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432))(S:Finset (Single (CSide m B)))
    (hS:∀ a ∈ w, ∀ r : Single (CSide m B), r.1.1 = a.1 → r ∈ S):
    Fine (Tset (CSide m B)) S (actualPortPhysicalWordParity432 w)
      (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w U):=by
  rw [actualPortEmuDressedActualLocalOperator432 X o U t R hR ord d Z hZ w]
  exact (actualPortPhysicalCARWordFine432 X U Z hZ w S hS).scale _
end
end Paper
#print axioms Paper.actualPortPhysicalCARGenFine432
#print axioms Paper.actualPortPhysicalCARLocalFine432
#print axioms Paper.actualPortPhysicalCARMixedFine432
#print axioms Paper.actualPortPhysicalCARWordFine432
#print axioms Paper.actualPortEmuDressedPhysicalFine432
