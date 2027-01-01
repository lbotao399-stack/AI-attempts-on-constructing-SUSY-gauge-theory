import XuGap.ActualFiniteSU2OverlapU01
import YM.Lattice.Site

/-! Exact coordinate formula from immutable ActualKernelReindex blob
9c4b2ec6eecc079e5265e582d978ce2980f5ce0c, registered against compiled
author Paper.Step02 and YM.Lattice.Site; no other old source imports. -/
noncomputable section
namespace B7ActualOldAuthorSiteCoordinate
open YM YM.Lattice
open XuGap.ActualFiniteSU2OverlapU01
variable (N:Side)
local instance : NeZero N.val:=⟨N.ne_zero⟩
abbrev NativeSite := XuGap.ActualFiniteSU2OverlapU01.Site N.val

def coordinateEquiv : NativeSite N ≃ (Fin 4→Fin N.val) where
  toFun := coord
  invFun := fun f=>(f 0,f 1,f 2,f 3)
  left_inv := by rintro ⟨a,b,c,d⟩;rfl
  right_inv := by intro f;funext i;fin_cases i <;> rfl

def siteEquiv (cut:YM.Lattice.Site N) : NativeSite N ≃ YM.Lattice.Site N :=
  (coordinateEquiv N).trans ((Equiv.piCongrRight fun _=>
    (ZMod.finEquiv N.val).toEquiv).trans (Equiv.addRight (cut+fun _=>1)))


theorem site_apply (cut:YM.Lattice.Site N)(x:NativeSite N)(i:Fin 4) :
    siteEquiv N cut x i=ZMod.finEquiv N.val (coord x i)+cut i+1 := by
  change ZMod.finEquiv N.val (coord x i)+(cut i+1)=_
  abel

theorem advance_coord (x:NativeSite N)(i j:Fin 4) :
    coord (advance x i) j=coord x j+if j=i then 1 else 0 := by
  rcases x with ⟨a,b,c,d⟩
  fin_cases i <;> fin_cases j <;> simp [coord,advance]

theorem advance_equal (cut:YM.Lattice.Site N)(x:NativeSite N)(i:Fin 4) :
    siteEquiv N cut (advance x i)=siteEquiv N cut x+step i := by
  funext j
  rw [site_apply,Pi.add_apply,advance_coord,map_add,site_apply]
  by_cases e:j=i
  · subst j
    simp [step]
    abel
  · simp [step,e]

theorem finEquiv_cast (n:ℕ)[NeZero n](f:Fin n) :
    ZMod.finEquiv n f=(f.val:ZMod n) := by
  rw [←ZMod.natCast_zmod_val (ZMod.finEquiv n f)]
  congr 1
  cases n with
  | zero=>exact Fin.elim0 f
  | succ n=>rfl

theorem standard_site_apply (x:NativeSite N)(i:Fin 4) :
    siteEquiv N (-1) x i=(coord x i).val := by
  rw [site_apply,finEquiv_cast]
  simp

end B7ActualOldAuthorSiteCoordinate
