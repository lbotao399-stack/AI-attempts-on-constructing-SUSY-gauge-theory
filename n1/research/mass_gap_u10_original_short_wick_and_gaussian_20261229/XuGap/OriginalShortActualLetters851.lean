import XuGap.OriginalShortOrderedWick851
import XuGap.OriginalShortProjectedScalar851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {F V:Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [AddCommGroup V] [Module ℂ V]
inductive OriginalShortLetter851 (F:Type)
  | create : F→OriginalShortLetter851 F
  | remove : F→OriginalShortLetter851 F
variable (create remove:F→(V→ₗ[ℂ]V))
 (hC:∀ x y,create (x+y)=create x+create y)
 (hR:∀ x y,remove (x+y)=remove x+remove y)
 (cc:∀ x y w,create x (create y w)+create y (create x w)=0)
 (rr:∀ x y w,remove x (remove y w)+remove y (remove x w)=0)
 (cr:∀ x y w,create x (remove y w)+remove y (create x w)=⟪y,x⟫_ℂ • w)
 (P M Mstar:F→ₗ[ℂ]F)
 (hP:∀ x y,⟪P x,y⟫_ℂ=⟪x,P y⟫_ℂ)
 (hP2:∀ x,P (P x)=P x)
 (hMstar:∀ x y,⟪Mstar x,y⟫_ℂ=⟪x,M y⟫_ℂ)
 (v:V)
 (hKillC:∀ x,create (M x) v=0)
 (hKillR:∀ y,remove (y-Mstar y) v=0)
/-- Literal projected fine letter before transfer; the actual same P
projects each type once, including full spin/color components. -/
def originalShortActualLetter851:OriginalShortLetter851 F→(V→ₗ[ℂ]V)
  | .create x=>create (x-P x)
  | .remove y=>remove (P y)
/-- Actual killing part of projected letter on displaced input; M is
original B K A_F, not a new orthogonal projection onto P. -/
def originalShortActualKill851:OriginalShortLetter851 F→(V→ₗ[ℂ]V)
  | .create x=>create (M (x-P x))
  | .remove y=>remove (P y-Mstar (P y))
def originalShortActualSurvivor851:OriginalShortLetter851 F→(V→ₗ[ℂ]V)
  | .create x=>create ((x-P x)-M (x-P x))
  | .remove y=>remove (Mstar (P y))
/-- Correct curved projected scalar kernel in original source order;
reversed order negates it because the actual orthogonal P kills the
projected mixed anticommutator. No use of curved M−P. -/
def originalShortActualPair851:OriginalShortLetter851 F→OriginalShortLetter851 F→ℂ
  | .create x,.remove y=>⟪P y,M (x-P x)⟫_ℂ
  | .remove y,.create x=> -⟪P y,M (x-P x)⟫_ℂ
  | _,_=>0
include hC hR in
theorem originalShortActualSplit851 (l:OriginalShortLetter851 F)(w:V):
    originalShortActualLetter851 create remove P l w=
      originalShortActualSurvivor851 create remove P M Mstar l w+
      originalShortActualKill851 create remove P M Mstar l w:=by
  cases l with
  | create x=>
    change create (x-P x) w=create ((x-P x)-M (x-P x)) w+create (M (x-P x)) w
    have h:(x-P x)-M (x-P x)+M (x-P x)=x-P x:=sub_add_cancel _ _
    have hh:=hC ((x-P x)-M (x-P x)) (M (x-P x))
    rw [h] at hh
    exact LinearMap.congr_fun hh w
  | remove y=>
    change remove (P y) w=remove (Mstar (P y)) w+remove (P y-Mstar (P y)) w
    have h:Mstar (P y)+(P y-Mstar (P y))=P y:=by abel
    have hh:=hR (Mstar (P y)) (P y-Mstar (P y))
    rw [h] at hh
    exact LinearMap.congr_fun hh w
include hKillC hKillR in
theorem originalShortActualKillKet851 (l:OriginalShortLetter851 F):
    originalShortActualKill851 create remove P M Mstar l v=0:=by
  cases l with
  | create x=>exact hKillC (x-P x)
  | remove y=>exact hKillR (P y)
include cc rr cr hP hP2 hMstar in
theorem originalShortActualCAR851 (l m:OriginalShortLetter851 F)(w:V):
    originalShortActualKill851 create remove P M Mstar l (originalShortActualLetter851 create remove P m w)+
      originalShortActualLetter851 create remove P m (originalShortActualKill851 create remove P M Mstar l w)=
      originalShortActualPair851 P M l m • w:=by
  cases l with
  | create x=>
    cases m with
    | create y=>simpa [originalShortActualKill851,originalShortActualLetter851,originalShortActualPair851] using cc (M (x-P x)) (y-P y) w
    | remove y=>exact cr (M (x-P x)) (P y) w
  | remove y=>
    cases m with
    | remove x=>simpa [originalShortActualKill851,originalShortActualLetter851,originalShortActualPair851] using rr (P y-Mstar (P y)) (P x) w
    | create x=>
      have hh:⟪P y-Mstar (P y),x-P x⟫_ℂ= -⟪P y,M (x-P x)⟫_ℂ:=by
        rw [inner_sub_left,hMstar,originalShortProjectedAnti851 P hP hP2,zero_sub]
      simpa [originalShortActualKill851,originalShortActualLetter851,originalShortActualPair851,hh,add_comm] using cr (x-P x) (P y-Mstar (P y)) w
#print axioms originalShortActualSplit851
#print axioms originalShortActualKillKet851
#print axioms originalShortActualCAR851
end
end XuGap.NativeSchwartz
