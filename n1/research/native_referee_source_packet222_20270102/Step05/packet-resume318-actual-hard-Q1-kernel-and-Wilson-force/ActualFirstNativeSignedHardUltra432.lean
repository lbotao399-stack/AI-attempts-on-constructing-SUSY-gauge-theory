import ActualFirstNativeHardPhysicalUltraBase432
import Mathlib.Data.Nat.ModEq
/-! Anchor-backed actual physical source coimport: only internal imports removed, narrow exact literal coordinate and reverse-route splits. -/

/-! Exact retained source body ActualFirstSignedHardOddRoot432 from first-hard-native-thin -/

/-! Literal odd hard site under the actual signed physical channel.
The genuine doubled scalar map preserves addition/subtraction modulo
2N, and the raw signed pivot is fineSite(centerMID), not raw cut.
No global affine field or independent soft signed convention. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstHardDoubleLift432(x:ZMod N.val):ZMod (N*2).val:=
  ((2*(x.val:ℤ):ℤ):ZMod (N*2).val)

theorem actualFirstHardDoubleLiftInt432(a:ℤ):
    actualFirstHardDoubleLift432 N (a:ZMod N.val)=((2*a:ℤ):ZMod (N*2).val):=by
  unfold actualFirstHardDoubleLift432
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  have h:(N.val:ℤ)∣a-(((a:ZMod N.val).val:ℤ):ℤ):=by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    simp
  obtain ⟨k,hk⟩:=h
  use k
  change 2*a-2*((a:ZMod N.val).val:ℤ)=(N.val:ℤ)*2*k
  nlinarith only [hk]

theorem actualFirstHardDoubleLiftAdd432(a b:ZMod N.val):
    actualFirstHardDoubleLift432 N (a+b)=actualFirstHardDoubleLift432 N a+actualFirstHardDoubleLift432 N b:=by
  have ha:((a.val:ℤ):ZMod N.val)=a:=by simp
  have hb:((b.val:ℤ):ZMod N.val)=b:=by simp
  rw [←ha,←hb,←Int.cast_add,actualFirstHardDoubleLiftInt432,
    actualFirstHardDoubleLiftInt432,actualFirstHardDoubleLiftInt432]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast]
  ring

theorem actualFirstHardDoubleLiftNeg432(a:ZMod N.val):
    actualFirstHardDoubleLift432 N (-a)= -actualFirstHardDoubleLift432 N a:=by
  have ha:((a.val:ℤ):ZMod N.val)=a:=by simp
  rw [←ha,←Int.cast_neg,actualFirstHardDoubleLiftInt432,actualFirstHardDoubleLiftInt432]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast]
  ring

theorem actualFirstHardDoubleLiftSub432(a b:ZMod N.val):
    actualFirstHardDoubleLift432 N (a-b)=actualFirstHardDoubleLift432 N a-actualFirstHardDoubleLift432 N b:=by
  rw [sub_eq_add_neg,actualFirstHardDoubleLiftAdd432,actualFirstHardDoubleLiftNeg432,←sub_eq_add_neg]

theorem actualFirstFineSiteDoubleRead432(x:Paper.Lattice N)(i:Fin 4):
    Paper.fineSite x i=actualFirstHardDoubleLift432 N (x i)+1:=by
  unfold Paper.fineSite actualFirstHardDoubleLift432
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  norm_num

def actualFirstSignedMIDSiteAt432(h:ActualFirstSignedChannel432)(center x:Paper.Lattice N):Paper.Lattice N:=
  center+actualFirstSignedSite432 h (x-center)

theorem actualFirstSignedFineOddRoot432(h:ActualFirstSignedChannel432)(center x:Paper.Lattice N):
    actualFirstSignedFineSiteAt432 N h center (Paper.fineSite x)=
      Paper.fineSite (actualFirstSignedMIDSiteAt432 N h center x):=by
  funext j
  let i:=h.1.symm j
  have h1:=actualFirstFineSiteDoubleRead432 N center j
  have h2:=actualFirstFineSiteDoubleRead432 N x i
  have h3:=actualFirstFineSiteDoubleRead432 N center i
  have h4:=actualFirstFineSiteDoubleRead432 N (actualFirstSignedMIDSiteAt432 N h center x) j
  rw [h4]
  change Paper.fineSite center j+(if h.2 i then Paper.fineSite x i-Paper.fineSite center i
    else -(Paper.fineSite x i-Paper.fineSite center i))=
      actualFirstHardDoubleLift432 N (center j+(if h.2 i then x i-center i else -(x i-center i)))+1
  rw [h1,h2,h3,actualFirstHardDoubleLiftAdd432]
  cases hs:h.2 i <;>
    simp only [hs,Bool.false_eq_true,if_false,if_true,actualFirstHardDoubleLiftSub432,
      actualFirstHardDoubleLiftNeg432] <;> ring

theorem actualFirstSignedSiteUnitStep432 {K:ℕ+}(h:ActualFirstSignedChannel432)
    (x:Paper.Lattice K)(i:Fin 4):
    actualFirstSignedSite432 h (x+Paper.unitStep i)=
      if h.2 i then actualFirstSignedSite432 h x+Paper.unitStep (h.1 i)
      else actualFirstSignedSite432 h x-Paper.unitStep (h.1 i):=by
  classical
  funext j
  let k:=h.1.symm j
  by_cases hj:j=h.1 i
  · subst j
    cases hs:h.2 i <;> simp [actualFirstSignedSite432,Paper.unitStep,Pi.add_apply,Pi.sub_apply,hs] <;> ring
  · have hk:k≠i:=by intro hh; apply hj;rw [←hh];exact (h.1.apply_symm_apply j).symm
    cases hkS:h.2 k <;> cases hiS:h.2 i <;>
      simp [actualFirstSignedSite432,Paper.unitStep,Pi.add_apply,Pi.sub_apply,
        Pi.single_apply,hj,hk,Ne.symm hj,Ne.symm hk,k,hkS,hiS]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedFineOddRoot432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedSiteUnitStep432

/-! Exact retained source body ActualFirstSignedHardMIDRead432 from first-hard-native-thin -/

/-! Exact original signed fine pull commutes with the literal hard two
stored product, using its true odd pivot. In a negative orientation,
both actual raw stored predecessors reverse their order before inversion.
This supplies the true all-H soft MID input, not an independent fitted
signed cochain. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N:ℕ+)

theorem actualFirstSignedFineSiteStep432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2))(i:Fin 4):
    actualFirstSignedFineSiteAt432 N h center (x+Paper.unitStep i)=
      if h.2 i then actualFirstSignedFineSiteAt432 N h center x+Paper.unitStep (h.1 i)
      else actualFirstSignedFineSiteAt432 N h center x-Paper.unitStep (h.1 i):=by
  unfold actualFirstSignedFineSiteAt432
  rw [show x+Paper.unitStep i-Paper.fineSite center=(x-Paper.fineSite center)+Paper.unitStep i by abel,
    actualFirstSignedSiteUnitStep432]
  cases hs:h.2 i <;> simp [hs] <;> abel

def actualFirstSignedMIDStoredAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (e:Paper.Lattice N×Fin 4):Paper.Lattice N×Fin 4:=
  let y:=actualFirstSignedMIDSiteAt432 N h center e.1
  let j:=h.1 e.2
  (if h.2 e.2 then y else y-Paper.unitStep j,j)

theorem actualFirstSignedHardTwoStored432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (e:Paper.Lattice N×Fin 4):
    let q:=actualFirstSignedMIDStoredAt432 N h center e
    if h.2 e.2 then
      actualFirstSignedFineStoredAt432 N h center (Paper.fineSite e.1,e.2)=
        (Paper.fineSite q.1,q.2) ∧
      actualFirstSignedFineStoredAt432 N h center (Paper.fineSite e.1+Paper.unitStep e.2,e.2)=
        (Paper.fineSite q.1+Paper.unitStep q.2,q.2)
    else
      actualFirstSignedFineStoredAt432 N h center (Paper.fineSite e.1,e.2)=
        (Paper.fineSite q.1+Paper.unitStep q.2,q.2) ∧
      actualFirstSignedFineStoredAt432 N h center (Paper.fineSite e.1+Paper.unitStep e.2,e.2)=
        (Paper.fineSite q.1,q.2):=by
  classical
  rcases e with ⟨y,i⟩
  let z:=actualFirstSignedMIDSiteAt432 N h center y
  let j:=h.1 i
  have h1:actualFirstSignedFineSiteAt432 N h center (Paper.fineSite y)=Paper.fineSite z:=
    actualFirstSignedFineOddRoot432 N h center y
  have h2:=actualFirstSignedFineSiteStep432 N h center (Paper.fineSite y) i
  rw [h1] at h2
  cases hs:h.2 i
  · simp only [hs,Bool.false_eq_true,if_false] at h2 ⊢
    have h3:=actualFirstOddHardSiteTwice432 N (z-Paper.unitStep j) j
    rw [sub_add_cancel] at h3
    unfold actualFirstSignedMIDStoredAt432 actualFirstSignedFineStoredAt432
    simp only [hs,Bool.false_eq_true,if_false,h1,h2]
    change (Paper.fineSite z-Paper.unitStep j,j)=(Paper.fineSite (z-Paper.unitStep j)+Paper.unitStep j,j)∧
      (Paper.fineSite z-Paper.unitStep j-Paper.unitStep j,j)=(Paper.fineSite (z-Paper.unitStep j),j)
    rw [h3]
    constructor <;> congr 1 <;> abel
  · simp only [hs,if_true] at h2 ⊢
    unfold actualFirstSignedMIDStoredAt432 actualFirstSignedFineStoredAt432
    simp [hs,h1,h2,z,j]

theorem actualFirstSignedHardMIDRead432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (U:Paper.GaugeField (N*2))(e:Paper.Lattice N×Fin 4):
    Paper.fermionLinks (actualFirstSignedFinePullFieldAt432 N h center U) e=
      if h.2 e.2 then Paper.fermionLinks U (actualFirstSignedMIDStoredAt432 N h center e)
      else (Paper.fermionLinks U (actualFirstSignedMIDStoredAt432 N h center e))⁻¹:=by
  have hr:=actualFirstSignedHardTwoStored432 N h center e
  dsimp only at hr
  unfold Paper.fermionLinks actualFirstSignedFinePullFieldAt432
  cases hs:h.2 e.2
  · simp only [hs,Bool.false_eq_true,if_false] at hr ⊢
    rw [hr.1,hr.2,mul_inv_rev]
  · simp only [hs,if_true] at hr ⊢
    rw [hr.1,hr.2]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedHardTwoStored432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedHardMIDRead432

/-! Exact retained source body ActualFirstNativeSignedMIDReindex432 from first-hard-native-thin -/

/-! Same native centered MID signed coordinate orientation as the
literal Paper hard pull center=cutN+1. The true predecessor in the
negative axis is mapped by actual original siteEquiv retreat,
not by an independently chosen chart. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualFirstMIDNativeRetreatRead432(cutN:Paper.Lattice N)(x:Site N.val)(i:Fin 4):
    siteEquiv N cutN (retreat x i)=siteEquiv N cutN x-Paper.unitStep i:=by
  have h:=advance_equal N cutN (retreat x i) i
  rw [advance_retreat] at h
  rw [h]
  abel

theorem actualFirstSignedMIDNativeSiteRebind432(cutN:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (x:Site N.val):
    siteEquiv N cutN (actualOldNativeSignedPhysicalSite432 h x)=
      actualFirstSignedMIDSiteAt432 N h (cutN+1) (siteEquiv N cutN x):=by
  funext j
  let i:=h.1.symm j
  rw [site_apply,finEquiv_cast]
  change ((coord (fromNativeSite (fun j=>let i:=h.1.symm j
    if h.2 i then toNativeSite x i else -(toNativeSite x i))) j).val:ZMod N.val)+cutN j+1=_
  rw [fromNativeSiteCoord]
  change (if h.2 i then toNativeSite x i else -(toNativeSite x i))+cutN j+1=
    cutN j+1+(if h.2 i then siteEquiv N cutN x i-(cutN i+1) else -(siteEquiv N cutN x i-(cutN i+1)))
  rw [site_apply,finEquiv_cast]
  unfold toNativeSite
  cases hs:h.2 i <;> simp [hs] <;> ring

theorem actualFirstSignedMIDNativeStoredRebind432(cutN:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (e:Link N.val):
    actualFirstSignedMIDStoredAt432 N h (cutN+1) (siteEquiv N cutN e.1,e.2)=
      (siteEquiv N cutN (actualOldNativeSignedPhysicalStored432 h e).1,
        (actualOldNativeSignedPhysicalStored432 h e).2):=by
  unfold actualFirstSignedMIDStoredAt432 actualOldNativeSignedPhysicalStored432
  dsimp only
  cases hs:h.2 e.2 <;>
    simp [hs,actualFirstMIDNativeRetreatRead432,actualFirstSignedMIDNativeSiteRebind432]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedMIDNativeStoredRebind432

/-! Exact retained source body ActualFirstNativeHardMidSignedRebind432 from first-hard-native-thin -/

/-! Literal first physical degree-one hard MID sum commutes with actual
signed H pull, in the same native centered cut. Positive keeps the two
stored halves, negative swaps them and negates. This bridges the
historical actual signed-MID-after-hard stationary table and the true
raw signed hard read used by the original native E1. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstRawMIDHalves432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (e:Link N.val):Link (N*2).val×Link (N*2).val:=
  let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1))
  ((x,e.2),(advance x e.2,e.2))

theorem actualFirstRawMIDHalvesRead432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (e:Link N.val):
    let q:=actualFirstRawMIDHalves432 N cutF cutN e
    (siteEquiv (N*2) cutF q.1.1,q.1.2)=(Paper.fineSite (siteEquiv N cutN e.1),e.2)∧
    (siteEquiv (N*2) cutF q.2.1,q.2.2)=(Paper.fineSite (siteEquiv N cutN e.1)+Paper.unitStep e.2,e.2):=by
  let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1))
  change (siteEquiv (N*2) cutF x,e.2)=(Paper.fineSite (siteEquiv N cutN e.1),e.2)∧
    (siteEquiv (N*2) cutF (advance x e.2),e.2)=(Paper.fineSite (siteEquiv N cutN e.1)+Paper.unitStep e.2,e.2)
  have hx:siteEquiv (N*2) cutF x=Paper.fineSite (siteEquiv N cutN e.1):=Equiv.apply_symm_apply _ _
  constructor
  · rw [hx]
  · rw [advance_equal (N*2) cutF,hx]

theorem actualFirstSignedNativeRawStoredPaper432(cutF:Paper.Lattice (N*2))
    (center:Paper.Lattice N)(h:ActualFirstSignedChannel432)(e:Link (N*2).val):
    let q:=actualFirstSignedFineNativeStored432 N cutF center h e
    (siteEquiv (N*2) cutF q.1,q.2)=
      actualFirstSignedFineStoredAt432 N h center (siteEquiv (N*2) cutF e.1,e.2):=by
  unfold actualFirstSignedFineNativeStored432
  dsimp
  rw [Equiv.apply_symm_apply]

theorem actualFirstNativeSignedHardTwoStoredRebind432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(e:Link N.val):
    let p:=actualFirstRawMIDHalves432 N cutF cutN e
    let q:=actualFirstRawMIDHalves432 N cutF cutN (actualOldNativeSignedPhysicalStored432 h e)
    if h.2 e.2 then
      actualFirstSignedFineNativeStored432 N cutF (cutN+1) h p.1=q.1∧
      actualFirstSignedFineNativeStored432 N cutF (cutN+1) h p.2=q.2
    else
      actualFirstSignedFineNativeStored432 N cutF (cutN+1) h p.1=q.2∧
      actualFirstSignedFineNativeStored432 N cutF (cutN+1) h p.2=q.1:=by
  let p:=actualFirstRawMIDHalves432 N cutF cutN e
  let se:=actualOldNativeSignedPhysicalStored432 h e
  let q:=actualFirstRawMIDHalves432 N cutF cutN se
  have hp:=actualFirstRawMIDHalvesRead432 N cutF cutN e
  have hq:=actualFirstRawMIDHalvesRead432 N cutF cutN se
  have hStore:=actualFirstSignedHardTwoStored432 N h (cutN+1) (siteEquiv N cutN e.1,e.2)
  dsimp only at hStore
  rw [actualFirstSignedMIDNativeStoredRebind432] at hStore
  have hinj:Function.Injective (fun e:Link (N*2).val=>(siteEquiv (N*2) cutF e.1,e.2)):=by
    intro u v he
    exact Prod.ext ((siteEquiv (N*2) cutF).injective (congrArg Prod.fst he)) (congrArg (fun x:Paper.Lattice (N*2)×Fin 4=>x.2) he)
  have hP1:=actualFirstSignedNativeRawStoredPaper432 N cutF (cutN+1) h p.1
  have hP2:=actualFirstSignedNativeRawStoredPaper432 N cutF (cutN+1) h p.2
  dsimp only at hP1 hP2
  rw [hp.1] at hP1
  rw [hp.2] at hP2
  cases hs:h.2 e.2
  · simp only [hs,Bool.false_eq_true,if_false] at hStore ⊢
    exact ⟨hinj (hP1.trans (hStore.1.trans hq.2.symm)),hinj (hP2.trans (hStore.2.trans hq.1.symm))⟩
  · simp only [hs,if_true] at hStore ⊢
    exact ⟨hinj (hP1.trans (hStore.1.trans hq.1.symm)),hinj (hP2.trans (hStore.2.trans hq.2.symm))⟩

theorem actualFirstNativeHardMidSignedRebind432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(A:ActualFirstNativePotential432 (N*2).val)(e:Link N.val×Fin 3):
    actualFirstNativeHardMidPotential432 N cutF cutN
      (actualFirstNativeSignedHardPotential432 N cutF (cutN+1) h A) e=
    if h.2 e.1.2 then actualFirstNativeHardMidPotential432 N cutF cutN A
      (actualOldNativeSignedPhysicalStored432 h e.1,e.2)
    else -actualFirstNativeHardMidPotential432 N cutF cutN A
      (actualOldNativeSignedPhysicalStored432 h e.1,e.2):=by
  have hR:=actualFirstNativeSignedHardTwoStoredRebind432 N cutF cutN h e.1
  let p:=actualFirstRawMIDHalves432 N cutF cutN e.1
  let q:=actualFirstRawMIDHalves432 N cutF cutN (actualOldNativeSignedPhysicalStored432 h e.1)
  change (if h.2 e.1.2 then A (actualFirstSignedFineNativeStored432 N cutF (cutN+1) h p.1,e.2)
      else -A (actualFirstSignedFineNativeStored432 N cutF (cutN+1) h p.1,e.2))+
    (if h.2 e.1.2 then A (actualFirstSignedFineNativeStored432 N cutF (cutN+1) h p.2,e.2)
      else -A (actualFirstSignedFineNativeStored432 N cutF (cutN+1) h p.2,e.2))=
    if h.2 e.1.2 then A (q.1,e.2)+A (q.2,e.2) else -(A (q.1,e.2)+A (q.2,e.2))
  cases hs:h.2 e.1.2
  · simp only [hs,Bool.false_eq_true,if_false] at hR ⊢
    rw [hR.1,hR.2]
    ring
  · simp only [hs,if_true] at hR ⊢
    rw [hR.1,hR.2]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeSignedHardTwoStoredRebind432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHardMidSignedRebind432
