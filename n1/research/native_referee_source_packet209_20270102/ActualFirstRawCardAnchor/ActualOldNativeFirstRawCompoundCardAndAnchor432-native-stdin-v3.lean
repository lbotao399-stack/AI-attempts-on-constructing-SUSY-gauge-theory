import OriginalActualCenteredCellLabelCount851
import ActualRegisteredPositiveFaceCore432
import OriginalActualPhysicalRowPriceBinding851
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic
namespace Paper
abbrev Lattice (N : ℕ+) := Fin 4 → ZMod N.val
end Paper
namespace Step17Source.Occupied.Reindex
noncomputable section
open Paper
variable (N:ℕ+)
instance : NeZero N.val:=⟨N.ne_zero⟩
abbrev SourceSite:=XuGap.ActualFiniteSU2OverlapU01.Site N.val
def coordinateEquiv : SourceSite N ≃ (Fin 4 → Fin N.val) where
  toFun := XuGap.ActualFiniteSU2OverlapU01.coord
  invFun := fun f => (f 0, f 1, f 2, f 3)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by intro f; funext i; fin_cases i <;> rfl
def siteEquiv (cut : Lattice N) : SourceSite N ≃ Lattice N :=
  (coordinateEquiv N).trans ((Equiv.piCongrRight fun _ => (ZMod.finEquiv N.val).toEquiv).trans
    (Equiv.addRight (cut + fun _ => 1)))
end
end Step17Source.Occupied.Reindex

namespace Step17Source.Occupied.HardTwo
noncomputable section
variable (N:ℕ+)
def hardMidParent (x : Paper.Lattice (N*2)) : Paper.Lattice N :=
  fun μ => (((x μ).val + 2*N.val-1)/2 : ℕ)
variable {N}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
def actualFirstHardParentDigit432 (x:Paper.Lattice (N*2)):Fin 4→Fin 2:=
  fun j=>⟨((x j).val+2*N.val-1)%2,Nat.mod_lt _ (by decide)⟩

theorem actualFirstHardParentDigitInjective432 (x y:Paper.Lattice (N*2))
    (hp:hardMidParent N x=hardMidParent N y)
    (hd:actualFirstHardParentDigit432 x=actualFirstHardParentDigit432 y):x=y:=by
  funext j
  let A:ℕ:=(x j).val+2*N.val-1
  let B:ℕ:=(y j).val+2*N.val-1
  have hN:0<N.val:=N.pos
  have hq:(A/2)≡(B/2) [MOD N.val]:=by
    have h:=congrArg (fun z:Paper.Lattice N=>(z j).val) hp
    simpa [hardMidParent,A,B,Nat.ModEq,ZMod.val_natCast] using h
  have hr:A%2=B%2:=congrArg (fun z:Fin 4→Fin 2=>(z j).val) hd
  have hA:A%2+2*(A/2)=A:=Nat.mod_add_div A 2
  have hB:B%2+2*(B/2)=B:=Nat.mod_add_div B 2
  have hab:A≡B [MOD 2*N.val]:=by
    have ha: A%2+2*(A/2)≡A%2+2*(B/2) [MOD 2*N.val]:=
      (hq.mul_left' 2).add_left (A%2)
    rw [←hr] at hB
    rw [hA, hB] at ha
    exact ha
  have hab1:(A+1)≡(B+1) [MOD 2*N.val]:=hab.add_right 1
  have hAx:A+1=(x j).val+2*N.val:=by omega
  have hBy:B+1=(y j).val+2*N.val:=by omega
  rw [hAx,hBy] at hab1
  have hxy:(x j).val≡(y j).val [MOD 2*N.val]:=
    Nat.ModEq.add_right_cancel' (2*N.val) hab1
  have hx:(x j).val<2*N.val:=by simpa [Nat.mul_comm] using (x j).val_lt
  have hy:(y j).val<2*N.val:=by simpa [Nat.mul_comm] using (y j).val_lt
  apply ZMod.val_injective
  exact hxy.eq_of_lt_of_lt hx hy


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHardParentDigitInjective432

namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualCenteredCellLabelCount851
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
abbrev FineLink (N:ℕ+) := Paper.Lattice (N*2) × Fin 4
abbrev FineCol (N:ℕ+) := FineLink N × Fin 3
def compoundNativeParent (cutN : Paper.Lattice N) (x : Paper.Lattice (N*2)) :
    NativeSite M.val :=
  nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm (hardMidParent N x))
variable {N M}
def actualFirstRawCompoundNearSites432 (L:ℕ)(cutN:Paper.Lattice N)
    (Q:Finset (NativeSite M.val)):Finset (Paper.Lattice (N*2)):=by
  classical
  exact Finset.univ.filter fun x=>compoundNativeParent N M L cutN x∈Q

def actualFirstRawCompoundNearCodes432 (L:ℕ)(hL:0<L)(cutN:Paper.Lattice N)
    (Q:Finset (NativeSite M.val)):
    actualFirstRawCompoundNearSites432 L cutN Q→
      (↑Q:Type)×(Fin 4→Fin L)×(Fin 4→Fin 2):=fun x=>
  let m:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N x.1)
  (⟨compoundNativeParent N M L cutN x.1,by
      exact (Finset.mem_filter.mp (show x.1∈(Finset.univ:Finset (Paper.Lattice (N*2))).filter
        (fun y=>compoundNativeParent N M L cutN y∈Q) from x.2)).2⟩,
    nativeChildOffset L hL m,actualFirstHardParentDigit432 x.1)

theorem actualFirstRawCompoundNearCodesInjective432
    (L:ℕ)(hL:0<L)(hn:N.val=L*M.val)(cutN:Paper.Lattice N)
    (Q:Finset (NativeSite M.val)):
    Function.Injective (actualFirstRawCompoundNearCodes432 L hL cutN Q):=by
  intro x y h
  apply Subtype.ext
  apply actualFirstHardParentDigitInjective432
  · apply (siteEquiv N cutN).symm.injective
    apply nativeCenteredDigitInjective L hL hn
    exact Prod.ext (congrArg (fun z=>z.1.val) h) (congrArg (fun z=>z.2.1) h)
  · exact congrArg (fun z=>z.2.2) h

theorem actualFirstRawCompoundNearSiteCard432
    (L:ℕ)(hL:0<L)(hn:N.val=L*M.val)(cutN:Paper.Lattice N)
    (Q:Finset (NativeSite M.val)):
    (actualFirstRawCompoundNearSites432 L cutN Q).card≤Q.card*(2*L)^4:=by
  classical
  have h:=Fintype.card_le_of_injective _
    (actualFirstRawCompoundNearCodesInjective432 L hL hn cutN Q)
  simpa [Fintype.card_pi,mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

def actualFirstRawCompoundNearCols432 (L:ℕ)(cutN:Paper.Lattice N)
    (Q:Finset (NativeSite M.val)):Finset (FineCol N):=by
  classical exact Finset.univ.filter fun q=>compoundNativeParent N M L cutN q.1.1∈Q

theorem actualFirstRawCompoundNearColCard432
    (L:ℕ)(hL:0<L)(hn:N.val=L*M.val)(cutN:Paper.Lattice N)
    (Q:Finset (NativeSite M.val)):
    (actualFirstRawCompoundNearCols432 L cutN Q).card≤12*(Q.card*(2*L)^4):=by
  classical
  let f:actualFirstRawCompoundNearCols432 L cutN Q→
      (actualFirstRawCompoundNearSites432 L cutN Q)×Fin 4×Fin 3:=fun q=>
      (⟨q.1.1.1,by
          have h:= (Finset.mem_filter.mp (show q.1∈(Finset.univ:Finset (FineCol N)).filter
            (fun k=>compoundNativeParent N M L cutN k.1.1∈Q) from q.2)).2
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,h⟩⟩,
       q.1.1.2,q.1.2)
  have hi:Function.Injective f:=by
    intro q r h
    apply Subtype.ext
    exact Prod.ext (Prod.ext (congrArg (fun z=>z.1.val) h)
      (congrArg (fun z=>z.2.1) h)) (congrArg (fun z=>z.2.2) h)
  have hf:=Fintype.card_le_of_injective f hi
  have hf':(actualFirstRawCompoundNearCols432 L cutN Q).card≤
      12*(actualFirstRawCompoundNearSites432 L cutN Q).card:=by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hf
  exact hf'.trans (Nat.mul_le_mul_left 12 (actualFirstRawCompoundNearSiteCard432 L hL hn cutN Q))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHardParentDigitInjective432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawCompoundNearSiteCard432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawCompoundNearColCard432

namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualCenteredCellLabelCount851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstRawCompoundColAnchor432(cutN:Paper.Lattice N)(q:FineCol N):NativeSite M.val:=
  compoundNativeParent N M L cutN q.1.1

abbrev ActualFirstRawCompoundColLabel432(L:ℕ):=
  (Fin 4→Fin L)×(Fin 4→Fin 2)×Fin 4×Fin 3

def actualFirstRawCompoundColLabel432(hL:0<L)(cutN:Paper.Lattice N)
    (q:FineCol N):ActualFirstRawCompoundColLabel432 L:=
  (nativeChildOffset L hL ((siteEquiv N cutN).symm (hardMidParent N q.1.1)),
   actualFirstHardParentDigit432 q.1.1,q.1.2,q.2)

theorem actualFirstRawCompoundColAnchorInjective432
    (hL:0<L)(hn:N.val=L*M.val)(cutN:Paper.Lattice N):
    Function.Injective (fun q:FineCol N=>(actualFirstRawCompoundColAnchor432 N M L cutN q,
      actualFirstRawCompoundColLabel432 N L hL cutN q)):=by
  intro q r h
  have hsite:q.1.1=r.1.1:=by
    apply actualFirstHardParentDigitInjective432
    · apply (siteEquiv N cutN).symm.injective
      apply nativeCenteredDigitInjective L hL hn
      have hp:=congrArg Prod.fst h
      have hd:=congrArg (fun z=>z.2.1) h
      exact Prod.ext hp hd
    · exact congrArg (fun z=>z.2.2.1) h
  exact Prod.ext (Prod.ext hsite (congrArg (fun z=>z.2.2.2.1) h))
    (congrArg (fun z=>z.2.2.2.2) h)


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawCompoundColAnchorInjective432

namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualCenteredCellLabelCount851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
open XuGap.ActualSixPhysicalRows851
abbrev RegisteredBond (m:ℕ):=Link m
abbrev AffineSlot (F B H:Type) := H×InputRow F B

abbrev Face (K:ℕ+):=Paper.Lattice K×Fin 4×Fin 4
def firstFineAnchor (cutN:Paper.Lattice N)(p:Face (N*2)):NativeSite M.val:=
  compoundNativeParent N M L cutN p.1
def componentFineFace {F B C K H:Type}(cutFine:Paper.Lattice (N*2))
    (X:H→ @XuGap.ActualPhysicalRowPriceBinding851.Input F B C K (N*2).val M.val)(h:H)(p:F):
    Face (N*2):=(siteEquiv (N*2) cutFine ((X h).fx p),(X h).fμ p,(X h).fν p)

theorem actualOldNativeToNativeSiteInjective432 {n:ℕ}[NeZero n]:
    Function.Injective (toNativeSite (m:=n)):=by
  intro x y h
  have hxy:∀i:Fin 4,coord x i=coord y i:=by
    intro i
    apply Fin.ext
    have he:=congrArg ZMod.val (congr_fun h i)
    simpa [toNativeSite,ZMod.val_natCast,Nat.mod_eq_of_lt (coord x i).isLt,
      Nat.mod_eq_of_lt (coord y i).isLt] using he
  rcases x with ⟨x0,x1,x2,x3⟩
  rcases y with ⟨y0,y1,y2,y3⟩
  have h0:x0=y0:=hxy 0
  have h1:x1=y1:=hxy 1
  have h2:x2=y2:=hxy 2
  have h3:x3=y3:=hxy 3
  simp [h0,h1,h2,h3]

variable {C K H:Type}[Fintype C][Fintype K][Fintype H][DecidableEq C]
variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (X:H→ @XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace (N*2).val) (RegisteredBond M.val) C K (N*2).val M.val)
set_option quotPrecheck false
local notation "Row" =>AffineSlot (RegisteredFace (N*2).val) (RegisteredBond M.val) H

def actualFirstRawCompoundRowAnchor432(a:Row):NativeSite M.val:=
  match a.2 with
  | .inl (p,_,_)=>firstFineAnchor N M L cutN (componentFineFace N M cutF X a.1 p)
  | .inr (b,_)=>toNativeSite ((X a.1).bond b).1

abbrev ActualFirstRegisteredRawRowLabel432(H:Type)(L:ℕ):=
  H×((HistTwo×Fin 2×Fin 3×(Fin 4→Fin L)×(Fin 4→Fin 2))⊕(Fin 4×Fin 3))

def actualFirstRegisteredRawRowLabel432(hL:0<L)(a:Row):ActualFirstRegisteredRawRowLabel432 H L:=
  (a.1,match a.2 with
    | .inl (p,i,c)=>
      let x:=siteEquiv (N*2) cutF p.1
      .inl (p.2,i,c,nativeChildOffset L hL ((siteEquiv N cutN).symm (hardMidParent N x)),
        actualFirstHardParentDigit432 x)
    | .inr (b,c)=>.inr (b.2,c))

theorem actualFirstRegisteredRawRowAnchorInjective432
    (hL:0<L)(hn:N.val=L*M.val)
    (hf:∀h p,(X h).fx p=p.1)(hb:∀h b,(X h).bond b=b):
    Function.Injective (fun a:Row=>(actualFirstRawCompoundRowAnchor432 N M L cutF cutN X a,
      actualFirstRegisteredRawRowLabel432 N M L cutF cutN hL a)):=by
  intro a b he
  rcases a with ⟨h,a|a⟩ <;> rcases b with ⟨k,b|b⟩
  · rcases a with ⟨⟨p,f⟩,i,c⟩
    rcases b with ⟨⟨q,g⟩,j,d⟩
    have hp:=congrArg Prod.fst he
    have hl:=congrArg Prod.snd he
    simp only [actualFirstRegisteredRawRowLabel432,Prod.mk.injEq,Sum.inl.injEq] at hl
    obtain ⟨rfl,rfl,rfl,rfl,hsoft,hhard⟩:=hl
    change compoundNativeParent N M L cutN (siteEquiv (N*2) cutF ((X h).fx (p,f)))=
      compoundNativeParent N M L cutN (siteEquiv (N*2) cutF ((X h).fx (q,f))) at hp
    rw [hf h (p,f),hf h (q,f)] at hp
    have hsite:siteEquiv (N*2) cutF p=siteEquiv (N*2) cutF q:=by
      apply actualFirstHardParentDigitInjective432
      · apply (siteEquiv N cutN).symm.injective
        apply nativeCenteredDigitInjective L hL hn
        exact Prod.ext hp hsoft
      · exact hhard
    have hq:p=q:=(siteEquiv (N*2) cutF).injective hsite
    subst q
    rfl
  · have hl:=congrArg Prod.snd he
    simp [actualFirstRegisteredRawRowLabel432] at hl
  · have hl:=congrArg Prod.snd he
    simp [actualFirstRegisteredRawRowLabel432] at hl
  · rcases a with ⟨⟨p,i⟩,c⟩
    rcases b with ⟨⟨q,j⟩,d⟩
    have hp:=congrArg Prod.fst he
    have hl:=congrArg Prod.snd he
    simp only [actualFirstRegisteredRawRowLabel432,Prod.mk.injEq,Sum.inr.injEq] at hl
    obtain ⟨rfl,rfl,rfl⟩:=hl
    change toNativeSite ((X h).bond (p,i)).1=toNativeSite ((X h).bond (q,i)).1 at hp
    rw [hb h (p,i),hb h (q,i)] at hp
    have hq:p=q:=actualOldNativeToNativeSiteInjective432 hp
    subst q
    rfl


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeToNativeSiteInjective432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredRawRowAnchorInjective432
