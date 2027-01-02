import ActualFirstPermittedRootGridUltra432
import Mathlib.Data.Fintype.EquivFin

/-! ActualPermittedHardCellCoordinates432 exact physical atlas source -/

/-! Literal physical hard-two cell coordinate split for the
permitted compound forest. Odd root 2x+1 and offsets 0,1 even at
wrap from 2N to 0. No independent choice of hard parent. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

abbrev ActualHardCellBits432 := Fin 4→Fin 2

def actualHardCellBits432 (x:Paper.Lattice (N*2)):ActualHardCellBits432:=
  fun j=>⟨((x j).val+2*N.val-1)%2, Nat.mod_lt _ (by decide)⟩

def actualHardCellEncode432 (m:Paper.Lattice N)(ε:ActualHardCellBits432):
    Paper.Lattice (N*2):=
  Paper.fineSite m+fun j=>((ε j).val:ZMod (N*2).val)

/-- Exact raw fine physical decomposition from its actual hard
predecessor parent. The modulus 2N removes the extra cyclic 2N
in the integer quotient; no floor(x/2) substitution. -/
theorem actualHardCellDecodeEncode432 (x:Paper.Lattice (N*2)):
    actualHardCellEncode432 N (hardMidParent N x) (actualHardCellBits432 N x)=x:=by
  funext j
  let a:ℕ:=(x j).val
  let q:ℕ:=(a+2*N.val-1)/2
  let b:ℕ:=(a+2*N.val-1)%2
  have hq:2*q+b=a+2*N.val-1:=by
    dsimp [q,b]
    omega
  have h0:Paper.fineSite (hardMidParent N x) j=((2*q+1:ℕ):ZMod (N*2).val):=by
    have hv:((hardMidParent N x) j).val=q%N.val:=by
      change ((q:ℕ):ZMod N.val).val=q%N.val
      exact ZMod.val_natCast _ _
    have hm:2*(q%N.val)+1 ≡ 2*q+1 [MOD (N*2).val]:=by
      rw [show (N*2).val=2*N.val by change N.val*2=2*N.val;omega]
      exact ((Nat.mod_modEq q N.val).mul_left' 2).add_right 1
    have hc:((2*(q%N.val)+1:ℕ):ZMod (N*2).val)=
        ((2*q+1:ℕ):ZMod (N*2).val):=(ZMod.natCast_eq_natCast_iff _ _ _).2 hm
    unfold Paper.fineSite
    rw [hv,hc]
  change Paper.fineSite (hardMidParent N x) j+(b:ZMod (N*2).val)=x j
  have hN:0<N.val:=N.pos
  have he:2*q+1+b=a+2*N.val:=by omega
  rw [h0,←Nat.cast_add,he,Nat.cast_add]
  have hz:((2*N.val:ℕ):ZMod (N*2).val)=0:=by
    rw [show 2*N.val=(N*2).val by change 2*N.val=N.val*2;omega]
    exact ZMod.natCast_self _
  rw [hz,add_zero]
  exact ZMod.natCast_zmod_val (x j)

/-- Physical hard internal unit offset when toggling a coordinate
bit. The original designated first half is exactly the edge from
all-zero bits to the one-axis bit. -/
def actualHardCellSingleBit432 (j:Fin 4):ActualHardCellBits432:=
  fun i=>if i=j then 1 else 0

theorem actualHardCellEncodeZero432 (m:Paper.Lattice N):
    actualHardCellEncode432 N m 0=Paper.fineSite m:=by
  funext j
  change Paper.fineSite m j+((0:Fin 2).val:ZMod (N*2).val)=Paper.fineSite m j
  rw [Fin.val_zero,Nat.cast_zero,add_zero]

theorem actualHardCellEncodeSingle432 (m:Paper.Lattice N)(j:Fin 4):
    actualHardCellEncode432 N m (actualHardCellSingleBit432 j)=
      Paper.fineSite m+Paper.unitStep j:=by
  funext i
  change Paper.fineSite m i+((actualHardCellSingleBit432 j i).val:ZMod (N*2).val)=Paper.fineSite m i+Paper.unitStep j i
  by_cases h:i=j
  · subst i
    rw [show actualHardCellSingleBit432 j j=1 by simp [actualHardCellSingleBit432]]
    rw [Fin.val_one,Nat.cast_one]
    rw [show Paper.unitStep (N:=N*2) j j=1 by exact Pi.single_eq_same _ _]
  · rw [show actualHardCellSingleBit432 j i=0 by simp [actualHardCellSingleBit432,h]]
    rw [Fin.val_zero,Nat.cast_zero]
    rw [show Paper.unitStep (N:=N*2) j i=0 by exact Pi.single_eq_of_ne h _]

/-- Exact physical site equivalence with the actual hard parent
and bits as its explicit inverse. Equality of finite cardinalities
uses 2N in each of four coordinates, not a volume estimate. -/
def actualHardCellSiteEquiv432:
    (Paper.Lattice N×ActualHardCellBits432)≃Paper.Lattice (N*2) := by
  let f:Paper.Lattice N×ActualHardCellBits432→Paper.Lattice (N*2):=
    fun z=>actualHardCellEncode432 N z.1 z.2
  have hsurj:Function.Surjective f:=fun x=>
    ⟨(hardMidParent N x,actualHardCellBits432 N x),actualHardCellDecodeEncode432 N x⟩
  have hcard:Fintype.card (Paper.Lattice N×ActualHardCellBits432)=
      Fintype.card (Paper.Lattice (N*2)):=by
    have h1:Fintype.card (Paper.Lattice N)=N.val^4:=by
      change Fintype.card (Fin 4→ZMod N.val)=_
      rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
    have h2:Fintype.card (Paper.Lattice (N*2))=(N*2).val^4:=by
      change Fintype.card (Fin 4→ZMod (N*2).val)=_
      rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
    rw [Fintype.card_prod,h1,h2]
    change N.val^4*Fintype.card (Fin 4→Fin 2)=(N.val*2)^4
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,mul_pow]
  have hbij:Function.Bijective f:=(Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj,hcard⟩
  exact
    {toFun:=f
     invFun:=fun x=>(hardMidParent N x,actualHardCellBits432 N x)
     right_inv:=actualHardCellDecodeEncode432 N
     left_inv:=fun z=>hbij.1 (actualHardCellDecodeEncode432 N (f z))}

theorem actualHardCellEncodeParent432
    (m:Paper.Lattice N)(ε:ActualHardCellBits432):
    hardMidParent N (actualHardCellEncode432 N m ε)=m:=by
  exact congrArg Prod.fst ((actualHardCellSiteEquiv432 N).symm_apply_apply (m,ε))

theorem actualHardCellEncodeBits432 (m:Paper.Lattice N)(ε:ActualHardCellBits432):
    actualHardCellBits432 N (actualHardCellEncode432 N m ε)=ε:=by
  exact congrArg Prod.snd ((actualHardCellSiteEquiv432 N).symm_apply_apply (m,ε))

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardCellDecodeEncode432
#print axioms Step17Source.Occupied.HardTwo.actualHardCellEncodeSingle432

/-! ActualPermittedMIDCellCoordinates432 exact physical atlas source -/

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
  refine ⟨f,fun x=>(actualMIDCellParent432 N M L cutN x,actualMIDCellOffset432 N L hL cutN x),?_,?_⟩
  · intro z
    exact hb.1 (actualMIDCellDecodeEncode432 N M L hL hNM cutN (f z))
  · exact actualMIDCellDecodeEncode432 N M L hL hNM cutN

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
