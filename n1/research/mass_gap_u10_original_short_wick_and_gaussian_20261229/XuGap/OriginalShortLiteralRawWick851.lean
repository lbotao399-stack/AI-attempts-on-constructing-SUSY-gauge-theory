import XuGap.OriginalShortRawWick851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {F G V W:Type}
 [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
 [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
 (create:F→ₗ[ℂ](V→ₗ[ℂ]V)) (remove:F→(V→ₗ[ℂ]V))
 (createC removeC:G→(W→ₗ[ℂ]W))
 (hR:∀ x y,remove (x+y)=remove x+remove y)
 (cc:∀ x y w,create x (create y w)+create y (create x w)=0)
 (rr:∀ x y w,remove x (remove y w)+remove y (remove x w)=0)
 (cr:∀ x y w,create x (remove y w)+remove y (create x w)=⟪y,x⟫_ℂ • w)
 (csq:∀ x w,create x (create x w)=0)
 (M Mstar:F→ₗ[ℂ]F)(hMstar:∀ x y,⟪Mstar x,y⟫_ℂ=⟪x,M y⟫_ℂ)
 (vac:V)(hVac:∀ y,remove y vac=0)
 (L:List F)(hRange:∀ x,M x∈Submodule.span ℂ {z:F|z∈L})(hOcc:∀ x∈L,M x=x)
 (T:V→ₗ[ℂ]W) (Ep EhAdj:F→ₗ[ℂ]G)
 (hOC:∀ x w,T (create (x-M x) w)=createC (Ep x) (T w))
 (hOR:∀ y w,T (remove (Mstar y) w)=removeC (EhAdj y) (T w))
 (lam:ℂ)(w0:W)(hBase:T (originalShortWordAct851 create L vac)=lam • w0)
def originalShortLiteralRawOut851 :OriginalShortLetter851 F→(W→ₗ[ℂ]W)
  | .create x=>createC (Ep x)
  | .remove y=>removeC (EhAdj y)
include hR cc rr cr csq hMstar hVac hRange hOcc hOC hOR hBase in
/-- Literal original raw first insertion at the birth of a Short field.
The exact same displaced occupied wedge, inverse, raw CAR and open
ends are used, but γ is M/1−M in ordered opposite types, not the
subsequent projected pair. Original determinant scalar survives. -/
theorem originalShortLiteralRawWick851 (Wrd:List (OriginalShortLetter851 F)):
    T (originalShortWordAct851 (originalShortRawLetter851 create remove) Wrd (originalShortWordAct851 create L vac))=
      originalShortWickUnfold851 (originalShortLiteralRawOut851 createC removeC Ep EhAdj)
        (originalShortRawLetterPair851 M) (lam • w0) Wrd.length Wrd:=by
  let v:=originalShortWordAct851 create L vac
  have hc:∀ x,create (M x) v=0:=originalShortActualCreationKill851 create cc csq vac M L hRange
  have hr:∀ y,remove (y-Mstar y) v=0:=originalShortActualRemovalKill851 create remove cr vac M Mstar hMstar L hOcc hVac
  have ho:∀ l w,T (originalShortRawSurvivor851 create remove M Mstar l w)=originalShortLiteralRawOut851 createC removeC Ep EhAdj l (T w):=by
    intro l w
    cases l with
    | create x=>exact hOC x w
    | remove y=>exact hOR y w
  exact originalShortWickUnfold_exact851 (originalShortRawLetter851 create remove)
    (originalShortRawKill851 create remove M Mstar) (originalShortRawSurvivor851 create remove M Mstar)
    (originalShortRawLetterPair851 M) v
    (originalShortRawKillKet851 create remove M Mstar v hc hr)
    (originalShortRawCAR851 create remove cc rr cr M Mstar hMstar)
    (originalShortRawSplit851 create remove (fun x y=>create.map_add x y) hR M Mstar)
    T (originalShortLiteralRawOut851 createC removeC Ep EhAdj) (lam • w0) hBase ho Wrd.length Wrd le_rfl
#print axioms originalShortLiteralRawWick851
end
end XuGap.NativeSchwartz
