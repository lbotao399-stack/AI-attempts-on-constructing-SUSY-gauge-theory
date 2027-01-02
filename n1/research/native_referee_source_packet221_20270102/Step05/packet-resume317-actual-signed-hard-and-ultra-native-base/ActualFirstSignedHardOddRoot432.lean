import ActualFirstSignedPhysicalStoreCore432
import Mathlib.Data.Nat.ModEq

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
