import ActualFirstHardTwoOwnerInput432
import ActualHardTwoGeometry
import ActualFirstSignedPhysicalStoredRead432
import Mathlib.Data.Fintype.EquivFin

/-! Literal physical hard-two cell coordinate split for the
permitted compound forest. Odd root 2x+1 and offsets 0,1 even at
wrap from 2N to 0. No independent choice of hard parent. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
variable (N:ℕ+)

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
  have h0:Paper.fineSite (hardMidParent N x) j=
      ((2*(q:ℤ)+1:ℤ):ZMod (N*2).val):=by
    change actualFirstDoubleLift432 N (hardMidParent N x j)+1=_
    rw [show hardMidParent N x j=((q:ℤ):ZMod N.val) by
      simp [hardMidParent,q,a],actualFirstDoubleLift_int432]
    push_cast
    ring
  simp only [actualHardCellEncode432,Pi.add_apply,h0,actualHardCellBits432]
  change ((2*(q:ℤ)+1:ℤ):ZMod (N*2).val)+((b:ℕ):ZMod (N*2).val)=x j
  have he:2*(q:ℤ)+1+b=(a:ℤ)+2*N.val:=by exact_mod_cast (by omega : 2*q+1+b=a+2*N.val)
  rw [←Int.cast_natCast b,←Int.cast_add,he]
  push_cast
  have hz:((2*N.val:ℕ):ZMod (N*2).val)=0:=by
    rw [show 2*N.val=(N*2).val by change 2*N.val=N.val*2; omega]
    exact ZMod.natCast_self _
  rw [show (2:ZMod (N*2).val)*(N.val:ZMod (N*2).val)=
    ((2*N.val:ℕ):ZMod (N*2).val) by push_cast; rfl,hz,add_zero]
  simp [a]

/-- Physical hard internal unit offset when toggling a coordinate
bit. The original designated first half is exactly the edge from
all-zero bits to the one-axis bit. -/
def actualHardCellSingleBit432 (j:Fin 4):ActualHardCellBits432:=
  fun i=>if i=j then 1 else 0

theorem actualHardCellEncodeZero432 (m:Paper.Lattice N):
    actualHardCellEncode432 N m 0=Paper.fineSite m:=by
  funext j
  simp [actualHardCellEncode432]

theorem actualHardCellEncodeSingle432 (m:Paper.Lattice N)(j:Fin 4):
    actualHardCellEncode432 N m (actualHardCellSingleBit432 j)=
      Paper.fineSite m+Paper.unitStep j:=by
  funext i
  by_cases h:i=j <;> simp [actualHardCellEncode432,actualHardCellSingleBit432,
    Paper.unitStep,Pi.single_apply,h]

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
    simp [Paper.Lattice,ActualHardCellBits432,Fintype.card_prod,Fintype.card_fun,mul_pow]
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
