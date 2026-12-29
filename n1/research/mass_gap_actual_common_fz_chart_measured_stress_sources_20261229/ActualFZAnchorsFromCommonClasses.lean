import XuGap.ActualFZFromCommonClasses
import XuGap.ActualCommonClassDerivative
import XuGap.ActualFreeFZLabelAnchors
noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace XuGap
variable {H W:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] {S:JointSpectrum H}
  (F:ContinuumFields S.resolution (Bool×W)) (K:ActualOperators8Labels F)
  (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (read:∀ f p w,R f p w=(F.smear (p,w) f.val).act)
  (hParity:∀ i,F.parity i=i.1)
  (q bar:Fin 2→Module.End ℂ W)
  (hq:∀ a p w,K.qLabel a (p,w)=(!p,q a w))
  (hb:∀ a p w,K.barLabel a (p,w)=(!p,bar a w))
  (s:W) (J:Fin 2→Fin 2→W)
  (hReal:∀ i j,F.conjugate (false,J i j)=(false,J j i))
  (cX c₀:ℂ) (hcX:cX≠0)
  (hChiral:∀ i,bar i s=0)
  (hWard:∀ i,bar 1 (J i 0)-bar 0 (J i 1)=cX • q i s)
local notation "G" => actualFZ_fromCommonClasses F K R read q bar
  (fun a w=>hq a false w) (fun a w=>hb a false w) hParity s J hReal cX c₀ hcX hChiral hWard

/-- The original common normalized curl identity, with the already fixed
Bstar phase, transports through the SAME physical mixed-action derivative. -/
theorem actualCommonFZ_curl_read (B:W)
    (hCurl:(-1/(2*cX):ℂ) •
      (actualCommonClassDeriv q bar 1 0 (bar 0 (J 0 0))-
       actualCommonClassDeriv q bar 0 0 (bar 0 (J 1 0)))=bar 1 B)
    (f:OriginalRealCompactTest):
    (G f).curl=F.susy.dotted 1 false (R f false B):=by
  have ha (i j:Fin 2):(G f).a i j=((-1/(2*cX))*descentPhase:ℂ) • R f true (bar 0 (J i j)):=by
    change (-1/(2*cX):ℂ) • F.susy.dotted 0 false (F.smear (false,J i j) f.val).act=_
    rw [←read,actualCommonClassBar_read F K R read hParity bar hb,smul_smul]
    rfl
  rw [FZ.curl,ha,ha,map_smul,map_smul,
    actualCommonClassDeriv_read F K R read hParity q bar hq hb,
    actualCommonClassDeriv_read F K R read hParity q bar hq hb,
    actualCommonClassBar_read F K R read hParity bar hb]
  have h:=congrArg (R f true) hCurl
  simp only [map_smul,map_sub] at h
  simp only [Bool.not_false]
  calc
    _ = descentPhase • ((-1/(2*cX):ℂ) •
          (R f true (actualCommonClassDeriv q bar 1 0 (bar 0 (J 0 0)))-
           R f true (actualCommonClassDeriv q bar 0 0 (bar 0 (J 1 0))))) := by
      module
    _ = _ := by rw [h]

theorem actualRealCompact_integral_real (f:OriginalRealCompactTest):
    conj (∫ x,f.val x)=(∫ x,f.val x):=by
  rw [←integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall f.property.2)

/-- Build the literal original anomaly labels and normalized curl seed
using the same tagged common field algebra and same sector FZ. -/
def actualFreeFZAnchors_fromCommonClasses
    (sstar one B:W) (hStar:F.conjugate (false,s)=(false,sstar))
    (hOne:∀ f:OriginalRealCompactTest,R f false one=(∫ x,f.val x) • 1)
    (hCurl:(-1/(2*cX):ℂ) •
      (actualCommonClassDeriv q bar 1 0 (bar 0 (J 0 0))-
       actualCommonClassDeriv q bar 0 0 (bar 0 (J 1 0)))=bar 1 B):
    ActualFreeFZAnchors F :=
  ActualFreeFZAnchors.fromLabels F G cX (fun _=>rfl)
    (fun i j=>(false,J i j)) (false,cX • s+c₀ • one)
    (false,conj cX • sstar+conj c₀ • one) (false,B)
    (fun i j=>hParity (false,J i j)) (hParity _) (hParity _) (hParity _)
    (fun _ _ _=>rfl)
    (by
      intro f
      change (F.smear (false,cX • s+c₀ • one) f.val).act =
        anomaly cX (c₀*(∫ x,f.val x)) (F.smear (false,s) f.val).act
      rw [←read,map_add,map_smul,map_smul,hOne,read,smul_smul,anomaly])
    (by
      intro f
      change (F.smear (false,conj cX • sstar+conj c₀ • one) f.val).act =
        anomaly (conj cX) (conj (c₀*(∫ x,f.val x))) (F.smear (F.conjugate (false,s)) f.val).act
      rw [hStar,←read,map_add,map_smul,map_smul,hOne,read,smul_smul,
        map_mul,actualRealCompact_integral_real,anomaly])
    (fun f=>by
      rw [←read]
      exact actualCommonFZ_curl_read F K R read hParity q bar hq hb s J hReal cX c₀ hcX hChiral hWard B hCurl f)
#print axioms XuGap.actualCommonFZ_curl_read
#print axioms XuGap.actualRealCompact_integral_real
#print axioms XuGap.actualFreeFZAnchors_fromCommonClasses
end XuGap
