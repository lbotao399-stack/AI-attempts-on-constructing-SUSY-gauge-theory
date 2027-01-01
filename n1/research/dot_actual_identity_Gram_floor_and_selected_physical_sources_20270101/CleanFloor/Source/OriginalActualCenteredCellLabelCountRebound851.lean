import OriginalActualCenteredCellDigitCore851
import ActualOldNativeInnerOwnerExactCore432
import OriginalActualOwnerAnchorCountRebound851
import Mathlib.Tactic

/-! Native centered physical cells: true parent plus literal remainder
uniquely identify a fine site, including at the seam. Hence the
physical ancillary frozen and local-log rows have at most the actual
L^4 per-cell fine-site multiplicity, not an additional fitted cap. -/
namespace XuGap.ActualCenteredCellLabelCount851
open ActualGeneratedSeedGeometry851 ActualNativeFaceSelectorBall851
open ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem nativeFineLinkCountPerCell (L:ℕ)(hL:0<L)(hn:n=L*m)
    (A:Finset (ActualFiniteSU2OverlapU01.Link n))(p:NativeSite m)
    (hA:∀ e∈A,nativeCenteredParent (m:=m) L e.1=p):
    A.card≤L^4*4:=by
  classical
  let f:ActualFiniteSU2OverlapU01.Link n→(Fin 4→Fin L)×Fin 4:=
    fun e=>(nativeChildOffset L hL e.1,e.2)
  have hinj:∀ x∈A,∀ y∈A,f x=f y→x=y:=by
    intro x hx y hy he
    apply Prod.ext
    · apply nativeCenteredDigitInjective L hL hn
      apply Prod.ext
      · change nativeCenteredParent (m:=m) L x.1=nativeCenteredParent (m:=m) L y.1
        rw [hA x hx,hA y hy]
      · exact (congrArg (fun z=>(z.1 : Fin 4→Fin L)) he)
    · exact by have hz:=congrArg Prod.snd he; exact hz
  have hh:(A.image f).card=A.card:=Finset.card_image_of_injOn (fun x hx y hy he=>hinj x hx y hy he)
  rw [←hh]
  calc
    _≤Fintype.card ((Fin 4→Fin L)×Fin 4):=Finset.card_le_univ _
    _=_:=by simp [Fintype.card_pi]

omit [NeZero n] [NeZero m] in
theorem nativeFineColorCountPerCell (L:ℕ)(hL:0<L)(hn:n=L*m)
    (A:Finset (ActualFiniteSU2OverlapU01.Slot n))(p:NativeSite m)
    (hA:∀ e∈A,nativeCenteredParent (m:=m) L e.1=p):
    A.card≤L^4*12:=by
  classical
  let f:ActualFiniteSU2OverlapU01.Slot n→(Fin 4→Fin L)×(Fin 4×Fin 3):=
    fun e=>(nativeChildOffset L hL e.1,e.2)
  have hinj:∀ x∈A,∀ y∈A,f x=f y→x=y:=by
    intro x hx y hy he
    apply Prod.ext
    · apply nativeCenteredDigitInjective L hL hn
      apply Prod.ext
      · change nativeCenteredParent (m:=m) L x.1=nativeCenteredParent (m:=m) L y.1
        rw [hA x hx,hA y hy]
      · exact (congrArg (fun z=>(z.1 : Fin 4→Fin L)) he)
    · exact by have hz:=congrArg Prod.snd he; exact hz
  have hh:(A.image f).card=A.card:=Finset.card_image_of_injOn (fun x hx y hy he=>hinj x hx y hy he)
  rw [←hh]
  calc
    _≤Fintype.card ((Fin 4→Fin L)×(Fin 4×Fin 3)):=Finset.card_le_univ _
    _=_:=by simp [Fintype.card_pi]

end
end XuGap.ActualCenteredCellLabelCount851
#print axioms XuGap.ActualCenteredCellLabelCount851.nativeCenteredDigitInjective
#print axioms XuGap.ActualCenteredCellLabelCount851.nativeFineLinkCountPerCell
#print axioms XuGap.ActualCenteredCellLabelCount851.nativeFineColorCountPerCell
