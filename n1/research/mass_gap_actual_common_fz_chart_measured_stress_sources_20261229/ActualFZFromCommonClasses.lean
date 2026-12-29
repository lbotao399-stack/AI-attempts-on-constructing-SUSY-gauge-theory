import XuGap.ActualFZFromOriginalWard
noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace XuGap
variable {H W:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] {S:JointSpectrum H}
  (F:ContinuumFields S.resolution (Bool×W)) (K:ActualOperators8Labels F)
  (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (read:∀ f p w,R f p w=(F.smear (p,w) f.val).act)
  (q bar:Fin 2→Module.End ℂ W)
  (hq:∀ a w,K.qLabel a (false,w)=(true,q a w))
  (hb:∀ a w,K.barLabel a (false,w)=(true,bar a w))
include read hb in
theorem actualCommonFZ_chiralRead (s:W) (hChiral:∀ i,bar i s=0)
    (f:OriginalRealCompactTest) (i:Fin 2):
    (F.smear (K.barLabel i (false,s)) f.val).act=0:=by
  rw [hb,←read,hChiral,map_zero]
include read hq hb in
theorem actualCommonFZ_wardRead (s:W) (J:Fin 2→Fin 2→W) (cX:ℂ)
    (hWard:∀ i,bar 1 (J i 0)-bar 0 (J i 1)=cX • q i s)
    (f:OriginalRealCompactTest) (i:Fin 2):
    (F.smear (K.barLabel 1 (false,J i 0)) f.val).act-
      (F.smear (K.barLabel 0 (false,J i 1)) f.val).act=
      cX • (F.smear (K.qLabel i (false,s)) f.val).act:=by
  rw [hb,hb,hq,←read,←read,←read,←map_sub,hWard,map_smul]
/-- The original normalized common algebraic FZ identities give the
actual real compact FZ object by the same sector's linear read. -/
def actualFZ_fromCommonClasses
    (hParity:∀ i,F.parity i=i.1)
    (s:W) (J:Fin 2→Fin 2→W)
    (hReal:∀ i j,F.conjugate (false,J i j)=(false,J j i))
    (cX c₀:ℂ) (hcX:cX≠0)
    (hChiral:∀ i,bar i s=0)
    (hWard:∀ i,bar 1 (J i 0)-bar 0 (J i 1)=cX • q i s)
    (f:OriginalRealCompactTest):FZ F.susy:=
  actualFZ_fromOriginalWard F K (false,s) (fun i j=>(false,J i j))
    (hParity _) (fun i j=>hParity (false,J i j)) hReal cX c₀ hcX
    (actualCommonFZ_chiralRead F K R read bar hb s hChiral)
    (actualCommonFZ_wardRead F K R read q bar hq hb s J cX hWard) f
#print axioms XuGap.actualCommonFZ_chiralRead
#print axioms XuGap.actualCommonFZ_wardRead
#print axioms XuGap.actualFZ_fromCommonClasses
end XuGap
