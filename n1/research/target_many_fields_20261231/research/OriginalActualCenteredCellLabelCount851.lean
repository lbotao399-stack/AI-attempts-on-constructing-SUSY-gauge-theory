import OriginalActualGeneratedSeedGeometry851
import OriginalActualOwnerAnchorCount851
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

def nativeChildOffset (L:ℕ)(hL:0<L)(x:ActualFiniteSU2OverlapU01.Site n):Fin 4→Fin L:=
  fun μ=>⟨((coord x μ).val+(L-1)/2)%L,Nat.mod_lt _ hL⟩

omit [NeZero n] [NeZero m] in
theorem nativeCenteredDigitInjective (L:ℕ)(hL:0<L)(hn:n=L*m):
    Function.Injective (fun x:ActualFiniteSU2OverlapU01.Site n=>
      (nativeCenteredParent (m:=m) L x,nativeChildOffset L hL x)):=by
  intro x y he
  have hp:=congrArg Prod.fst he
  have ho:=congrArg Prod.snd he
  have hcoord:∀ μ:Fin 4,coord x μ=coord y μ:=by
    intro μ
    apply Fin.ext
    let a:ℕ:=(coord x μ).val+(L-1)/2
    let b:ℕ:=(coord y μ).val+(L-1)/2
    have h1:a/L%m=b/L%m:=by
      have hh:=congrArg (fun p:NativeSite m=>(p μ).val) hp
      simpa [nativeCenteredParentVal,a,b] using hh
    have h2:a%L=b%L:=by
      have hh:=congrArg (fun f:Fin 4→Fin L=>(f μ).val) ho
      simpa [nativeChildOffset,a,b] using hh
    have hh1:a%n/L=b%n/L:=by rw [hn,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,h1]
    have hh2:a%n%L=b%n%L:=by rw [hn,Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,h2]
    have hmod:a%n=b%n:=by
      calc
        _=a%n%L+L*(a%n/L):=(Nat.mod_add_div _ _).symm
        _=b%n%L+L*(b%n/L):=by rw [hh1,hh2]
        _=_:=Nat.mod_add_div _ _
    have hz: (a:ZMod n)=(b:ZMod n):=by
      rw [←ZMod.natCast_mod a n,←ZMod.natCast_mod b n,hmod]
    dsimp [a,b] at hz
    push_cast at hz
    have heq:(((coord x μ).val:ℕ):ZMod n)=((coord y μ).val:ZMod n):=add_right_cancel hz
    have hv:=congrArg ZMod.val heq
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (coord x μ).isLt,Nat.mod_eq_of_lt (coord y μ).isLt] using hv
  rcases x with ⟨x0,x1,x2,x3⟩
  rcases y with ⟨y0,y1,y2,y3⟩
  have h0:x0=y0:=hcoord 0
  have h1:x1=y1:=hcoord 1
  have h2:x2=y2:=hcoord 2
  have h3:x3=y3:=hcoord 3
  simp [h0,h1,h2,h3]

omit [NeZero n] [NeZero m] in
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
