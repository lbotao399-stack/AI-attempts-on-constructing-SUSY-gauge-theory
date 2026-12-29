import XuGap.OriginalShortLiteralWick851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {F V:Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [AddCommGroup V] [Module ℂ V]
 (create remove:F→(V→ₗ[ℂ]V))
 (hC:∀ x y,create (x+y)=create x+create y)
 (hR:∀ x y,remove (x+y)=remove x+remove y)
 (cc:∀ x y w,create x (create y w)+create y (create x w)=0)
 (rr:∀ x y w,remove x (remove y w)+remove y (remove x w)=0)
 (cr:∀ x y w,create x (remove y w)+remove y (create x w)=⟪y,x⟫_ℂ • w)
 (M Mstar:F→ₗ[ℂ]F)(hMstar:∀ x y,⟪Mstar x,y⟫_ℂ=⟪x,M y⟫_ℂ)
 (v:V) (hKillC:∀ x,create (M x) v=0)(hKillR:∀ y,remove (y-Mstar y) v=0)
/-- Only the literal first raw insertion uses the unprojected letter.
Later marked flat-polynomial recursion uses OriginalShortActualLetter. -/
def originalShortRawLetter851:OriginalShortLetter851 F→(V→ₗ[ℂ]V)
  | .create x=>create x
  | .remove y=>remove y
def originalShortRawKill851:OriginalShortLetter851 F→(V→ₗ[ℂ]V)
  | .create x=>create (M x)
  | .remove y=>remove (y-Mstar y)
def originalShortRawSurvivor851:OriginalShortLetter851 F→(V→ₗ[ℂ]V)
  | .create x=>create (x-M x)
  | .remove y=>remove (Mstar y)
/-- Original Rectangular(7) raw reverse contraction is 1−M, not −M;
projected subsequent slots have zero anticommutator and reverse sign. -/
def originalShortRawLetterPair851:OriginalShortLetter851 F→OriginalShortLetter851 F→ℂ
  | .create x,.remove y=>⟪y,M x⟫_ℂ
  | .remove y,.create x=>⟪y,x-M x⟫_ℂ
  | _,_=>0
include hC hR in
theorem originalShortRawSplit851 (l:OriginalShortLetter851 F)(w:V):
    originalShortRawLetter851 create remove l w=originalShortRawSurvivor851 create remove M Mstar l w+
      originalShortRawKill851 create remove M Mstar l w:=by
  cases l with
  | create x=>
    change create x w=create (x-M x) w+create (M x) w
    have hh:=hC (x-M x) (M x)
    rw [sub_add_cancel] at hh
    exact LinearMap.congr_fun hh w
  | remove y=>
    change remove y w=remove (Mstar y) w+remove (y-Mstar y) w
    have hh:=hR (Mstar y) (y-Mstar y)
    rw [show Mstar y+(y-Mstar y)=y by abel] at hh
    exact LinearMap.congr_fun hh w
include hKillC hKillR in
theorem originalShortRawKillKet851 (l:OriginalShortLetter851 F):originalShortRawKill851 create remove M Mstar l v=0:=by
  cases l with
  | create x=>exact hKillC x
  | remove y=>exact hKillR y
include cc rr cr hMstar in
theorem originalShortRawCAR851 (l m:OriginalShortLetter851 F)(w:V):
    originalShortRawKill851 create remove M Mstar l (originalShortRawLetter851 create remove m w)+
      originalShortRawLetter851 create remove m (originalShortRawKill851 create remove M Mstar l w)=originalShortRawLetterPair851 M l m • w:=by
  cases l with
  | create x=>
    cases m with
    | create y=>simpa [originalShortRawLetter851,originalShortRawKill851,originalShortRawLetterPair851] using cc (M x) y w
    | remove y=>exact cr (M x) y w
  | remove y=>
    cases m with
    | remove x=>simpa [originalShortRawLetter851,originalShortRawKill851,originalShortRawLetterPair851] using rr (y-Mstar y) x w
    | create x=>
      have hh:⟪y-Mstar y,x⟫_ℂ=⟪y,x-M x⟫_ℂ:=by rw [inner_sub_left,hMstar,inner_sub_right]
      simpa [originalShortRawLetter851,originalShortRawKill851,originalShortRawLetterPair851,hh,add_comm] using cr x (y-Mstar y) w
#print axioms originalShortRawSplit851
#print axioms originalShortRawKillKet851
#print axioms originalShortRawCAR851
end
end XuGap.NativeSchwartz
