import ActualFirstFlatSignedFinalRoot432
import Mathlib.Data.Fintype.EquivFin

/-! Exact ordinary centered MID parent and local offsets, at the
literal native cut used by the first physical compound forest.
This is the original centered floor ((a+(L-1)/2)/L), not a new
parent or independent shifted lattice. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
variable (N M:ℕ+)(L:ℕ)

abbrev ActualMIDCellOffset432 (L:ℕ):=Fin 4→Fin L

def actualMIDCellCenter432 (hL:0<L):ActualMIDCellOffset432 L:=
  fun _=>⟨(L-1)/2,by omega⟩

def actualMIDCellOffset432 (hL:0<L)(cutN:Paper.Lattice N)(x:Paper.Lattice N):
    ActualMIDCellOffset432 L:=
  fun j=>⟨((coord ((siteEquiv N cutN).symm x) j).val+(L-1)/2)%L,
    Nat.mod_lt _ hL⟩

def actualMIDCellParent432 (cutN:Paper.Lattice N)(x:Paper.Lattice N):Paper.Lattice M:=
  nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm x)

def actualMIDCellEncode432 (cutN:Paper.Lattice N)
    (u:Paper.Lattice M)(r:ActualMIDCellOffset432 L):Paper.Lattice N:=
  actualFirstMIDRootGrid432 N M L cutN u+
    fun i=>((r i).val:ZMod N.val)-(((L-1)/2:ℕ):ZMod N.val)

theorem actualMIDCellDecodeEncode432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)(x:Paper.Lattice N):
    actualMIDCellEncode432 N M L cutN (actualMIDCellParent432 N M L cutN x)
      (actualMIDCellOffset432 N L hL cutN x)=x:=by
  funext j
  let a:ℕ:=(coord ((siteEquiv N cutN).symm x) j).val
  let q:ℕ:=(a+(L-1)/2)/L
  let r:ℕ:=(a+(L-1)/2)%L
  have hq:L*q+r=a+(L-1)/2:=by
    dsimp [q,r]
    rw [add_comm]
    exact Nat.mod_add_div _ _
  have hscale:actualFirstScaleMIDLift432 N M L
      (actualMIDCellParent432 N M L cutN x j)=((L:ℤ)*(q:ℤ):ℤ):=by
    change actualFirstScaleMIDLift432 N M L ((q:ℕ):ZMod M.val)=_
    rw [←Int.cast_natCast q,actualFirstScaleMIDLift_int432 N M L hNM]
  have hx:=congrFun ((siteEquiv N cutN).apply_symm_apply x) j
  rw [site_apply,finEquiv_cast] at hx
  simp only [actualMIDCellEncode432,actualFirstMIDRootGrid432,Pi.add_apply,
    hscale,actualMIDCellOffset432]
  change cutN j+1+((L:ℤ)*(q:ℤ):ℤ)+(((r:ℕ):ZMod N.val)-(((L-1)/2:ℕ):ZMod N.val))=x j
  push_cast
  have he:((L*q+r:ℕ):ZMod N.val)=((a+(L-1)/2:ℕ):ZMod N.val):=by rw [hq]
  push_cast at he
  rw [←hx]
  change cutN j+1+(L:ZMod N.val)*(q:ZMod N.val)+(r-(((L-1)/2:ℕ):ZMod N.val))=
    (a:ZMod N.val)+cutN j+1
  calc
    _=cutN j+1+((L:ZMod N.val)*(q:ZMod N.val)+(r:ZMod N.val))-(((L-1)/2:ℕ):ZMod N.val):=by ring
    _=_:=by rw [he]; ring

/-- Exact same centered physical MID atlas. No shortest-lift
choice is made at a wrapped boundary; the actual centered
signed offsets are r-(L-1)/2. -/
def actualMIDCellSiteEquiv432 (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N):
    (Paper.Lattice M×ActualMIDCellOffset432 L)≃Paper.Lattice N:=by
  let f:Paper.Lattice M×ActualMIDCellOffset432 L→Paper.Lattice N:=
    fun z=>actualMIDCellEncode432 N M L cutN z.1 z.2
  have hs:Function.Surjective f:=fun x=>
    ⟨(actualMIDCellParent432 N M L cutN x,actualMIDCellOffset432 N L hL cutN x),
      actualMIDCellDecodeEncode432 N M L hL hNM cutN x⟩
  have hcard:Fintype.card (Paper.Lattice M×ActualMIDCellOffset432 L)=Fintype.card (Paper.Lattice N):=by
    simp [Paper.Lattice,ActualMIDCellOffset432,Fintype.card_prod,Fintype.card_fun,hNM,mul_pow,mul_comm]
  have hb:Function.Bijective f:=(Fintype.bijective_iff_surjective_and_card f).2 ⟨hs,hcard⟩
  exact {toFun:=f
    invFun:=fun x=>(actualMIDCellParent432 N M L cutN x,actualMIDCellOffset432 N L hL cutN x)
    right_inv:=actualMIDCellDecodeEncode432 N M L hL hNM cutN
    left_inv:=fun z=>hb.1 (actualMIDCellDecodeEncode432 N M L hL hNM cutN (f z))}

theorem actualMIDCellEncodeCenter432 (hL:0<L)(cutN:Paper.Lattice N)(u:Paper.Lattice M):
    actualMIDCellEncode432 N M L cutN u (actualMIDCellCenter432 L hL)=
      actualFirstMIDRootGrid432 N M L cutN u:=by
  funext j
  simp [actualMIDCellEncode432,actualMIDCellCenter432]

theorem actualMIDCellParentEncode432 (hL:0<L)(hNM:N.val=L*M.val)
    (cutN:Paper.Lattice N)(u:Paper.Lattice M)(r:ActualMIDCellOffset432 L):
    actualMIDCellParent432 N M L cutN (actualMIDCellEncode432 N M L cutN u r)=u:=
  congrArg Prod.fst ((actualMIDCellSiteEquiv432 N M L hL hNM cutN).symm_apply_apply (u,r))

theorem actualMIDCellOffsetEncode432 (hL:0<L)(hNM:N.val=L*M.val)
    (cutN:Paper.Lattice N)(u:Paper.Lattice M)(r:ActualMIDCellOffset432 L):
    actualMIDCellOffset432 N L hL cutN (actualMIDCellEncode432 N M L cutN u r)=r:=
  congrArg Prod.snd ((actualMIDCellSiteEquiv432 N M L hL hNM cutN).symm_apply_apply (u,r))

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualMIDCellDecodeEncode432
#print axioms Step17Source.Occupied.HardTwo.actualMIDCellSiteEquiv432
