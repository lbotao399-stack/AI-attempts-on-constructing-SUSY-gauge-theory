import XuGap.OriginalShortWickUnfold851
import XuGap.OriginalShortDisplacedEnds851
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
 (P M Mstar:F→ₗ[ℂ]F)
 (hP:∀ x y,⟪P x,y⟫_ℂ=⟪x,P y⟫_ℂ)(hP2:∀ x,P (P x)=P x)
 (hMstar:∀ x y,⟪Mstar x,y⟫_ℂ=⟪x,M y⟫_ℂ)
 (vac:V)(hVac:∀ y,remove y vac=0)
 (L:List F)(hRange:∀ x,M x∈Submodule.span ℂ {z:F|z∈L})(hOcc:∀ x∈L,M x=x)
 (T:V→ₗ[ℂ]W) (Ep EhAdj:F→ₗ[ℂ]G)
 (hOC:∀ x w,T (create (x-M x) w)=createC (Ep x) (T w))
 (hOR:∀ y w,T (remove (Mstar y) w)=removeC (EhAdj y) (T w))
 (lam:ℂ)(w0:W)(hBase:T (originalShortWordAct851 create L vac)=lam • w0)
/-- Actual open-end read uses the original Ep†/Eh† on the *projected*
argument, with no separate output map after choosing the actual end. -/
def originalShortLiteralOut851 :OriginalShortLetter851 F→(W→ₗ[ℂ]W)
  | .create x=>createC (Ep (x-P x))
  | .remove y=>removeC (EhAdj (P y))
include hR cc rr cr csq hP hP2 hMstar hVac hRange hOcc hOC hOR hBase in
/-- Literal actual Rectangular(7) projected word expansion of the original
displaced occupied wedge, keeping its very same normalized determinant
lam and output wedge w0. The original compressed source supplies hOC/hOR
by augmented exterior pairing on every input ket. Actual M range and
identity on occupied columns supply killing, not independent Wick data.
All finite marked word lengths and inherited signs are covered. -/
theorem originalShortLiteralWick851 (Wrd:List (OriginalShortLetter851 F)):
    T (originalShortWordAct851 (originalShortActualLetter851 create remove P) Wrd (originalShortWordAct851 create L vac))=
      originalShortWickUnfold851 (originalShortLiteralOut851 createC removeC P Ep EhAdj)
        (originalShortActualPair851 P M) (lam • w0) Wrd.length Wrd:=by
  let v:=originalShortWordAct851 create L vac
  have hc:∀ x,create (M x) v=0:=originalShortActualCreationKill851 create cc csq vac M L hRange
  have hr:∀ y,remove (y-Mstar y) v=0:=originalShortActualRemovalKill851 create remove cr vac M Mstar hMstar L hOcc hVac
  have ho:∀ l w,T (originalShortActualSurvivor851 create remove P M Mstar l w)=originalShortLiteralOut851 createC removeC P Ep EhAdj l (T w):=by
    intro l w
    cases l with
    | create x=>exact hOC (x-P x) w
    | remove y=>exact hOR (P y) w
  exact originalShortWickUnfold_exact851
    (originalShortActualLetter851 create remove P)
    (originalShortActualKill851 create remove P M Mstar)
    (originalShortActualSurvivor851 create remove P M Mstar)
    (originalShortActualPair851 P M) v
    (originalShortActualKillKet851 create remove P M Mstar v hc hr)
    (originalShortActualCAR851 create remove cc rr cr P M Mstar hP hP2 hMstar)
    (originalShortActualSplit851 create remove (fun x y=>create.map_add x y) hR P M Mstar)
    T (originalShortLiteralOut851 createC removeC P Ep EhAdj) (lam • w0) hBase ho Wrd.length Wrd le_rfl
#print axioms originalShortLiteralWick851
end
end XuGap.NativeSchwartz
