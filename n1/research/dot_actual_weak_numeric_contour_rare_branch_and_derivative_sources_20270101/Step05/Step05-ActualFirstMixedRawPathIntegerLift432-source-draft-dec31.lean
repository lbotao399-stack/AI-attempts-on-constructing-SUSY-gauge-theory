import Step05ActualFirstSignedTiledBoxIntegerParent432
import ActualCompoundOwnerAncestorCounts432

/-! Actual first mixed route integer lift. The literal registered
hard parity is exact hardCellOffset; no replacement by old
ordinary child labels. The fineSite map doubles an integer
congruence before raw periodic projection. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
variable (N M:ℕ+)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstRegisteredHardParityOffset432(x:Paper.Lattice(N*2)):
    registeredHardParity N x=hardCellOffset N x:=by
  funext i
  apply Fin.ext
  unfold registeredHardParity hardCellOffset
  dsimp
  split <;> omega

theorem actualFirstFineSiteIntegerLift432(x:Paper.Lattice N)(i:Fin 4)(z:ℤ)
    (hz:x i=(z:ZMod N.val)):
    Paper.fineSite x i=((2*z+1:ℤ):ZMod((N*2).val)):=by
  let u:ℤ:=(x i).val
  have hu:(u:ZMod N.val)=(z:ZMod N.val):=by simpa [u] using hz
  obtain ⟨k,hk⟩:(N.val:ℤ)∣z-u:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hu
  have hd:((N*2).val:ℤ)∣(2*z+1)-(2*u+1):=by
    refine ⟨k,?_⟩
    have hN:((N*2).val:ℤ)=2*(N.val:ℤ):=by push_cast;ring
    rw [hN]
    linarith
  have hcast:((2*u+1:ℤ):ZMod((N*2).val))=((2*z+1:ℤ):ZMod((N*2).val)):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hd
  refine Eq.trans ?_ hcast
  rw [←ZMod.natCast_zmod_val (Paper.fineSite x i),fineSite_val]
  push_cast
  rfl

theorem actualFirstMIDCenteredIntegerLift432(L:ℕ)(hL:0<L)(m:Site N.val)(i:Fin 4):
    let u:ℤ:=(coord m i).val
    let y:ℤ:=((coord m i).val+(L-1)/2)/L
    let r:=actualCenteredMidResidue L (registeredResidue L hL m) i
    u=(L:ℤ)*y+r:=by
  intro u y r
  have h0:=Nat.mod_add_div ((coord m i).val+(L-1)/2) L
  unfold u y r actualCenteredMidResidue registeredResidue
  have h1:(((coord m i).val+(L-1)/2:ℕ):ℤ)=
    ((((coord m i).val+(L-1)/2)%L:ℕ):ℤ)+(L:ℤ)*(((((coord m i).val+(L-1)/2)/L):ℕ):ℤ):=by
    exact_mod_cast h0.symm
  push_cast at h1
  linarith

theorem actualFirstMixedRawNetInteger432(L y r z e:ℤ):
    (2*(L*y+r)+1+e)+(2*(L*z-r)-e)=2*L*(y+z)+1:=by ring

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstFineSiteIntegerLift432
