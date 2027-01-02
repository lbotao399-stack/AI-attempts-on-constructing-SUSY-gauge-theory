import OriginalActualGeneratedSeedGeometry851
import ActualOrdinaryPositiveRowsSymbol432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851
abbrev MidResidue (L:ℕ):=Fin 4→Fin L
def registeredResidue {n:ℕ}(L:ℕ)(hL:0<L)(x:Site n):MidResidue L:=
  fun i=>⟨((coord x i).val+(L-1)/2)%L,Nat.mod_lt _ hL⟩
def actualCenteredMidResidue (L:ℕ)(r:MidResidue L):LiftVector:=
  fun μ=>((r μ).val:ℤ)-(((L-1)/2:ℕ):ℤ)
variable {m:ℕ}
def registeredCellHit (p:NativeSite m)(z:LiftVector)(y:Site m):Prop:=
  ∀ i,p i+(z i:ZMod m)=toNativeSite y i
def registeredMixedDisplacement (L:ℕ)(r z:LiftVector):LiftVector:=
  fun i=>(L:ℤ)*z i-r i
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.registeredResidue
#print axioms Step17Source.Occupied.HardTwo.registeredMixedDisplacement
