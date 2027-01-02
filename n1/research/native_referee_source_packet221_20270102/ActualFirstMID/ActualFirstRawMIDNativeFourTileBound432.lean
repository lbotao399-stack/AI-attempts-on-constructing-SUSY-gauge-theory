import ActualOldNativeFirstSignedRawMIDRead432
import ActualFirstHardSquareFourTileChord432
import Mathlib.Data.Nat.ModEq

/-! True original Paper odd hard site map, same native physical
cut reindex. Positive one MID step is exactly two raw physical
stored unit steps, including short-period wrap. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstOddHardSiteTwice432(y:Paper.Lattice N)(i:Fin 4):
    Paper.fineSite (y+Paper.unitStep i)=
      Paper.fineSite y+Paper.unitStep i+Paper.unitStep i:=by
  funext j
  by_cases h:i=j
  · subst j
    have hv:((y i+1):ZMod N.val).val=((y i).val+1)%N.val:=by
      rw [←ZMod.val_natCast]
      congr 1
      push_cast
      simp
    have hm:2*(((y i).val+1)%N.val)+1 ≡ 2*((y i).val+1)+1 [MOD (N*2).val]:=by
      rw [show (N*2).val=2*N.val by change N.val*2=2*N.val;omega]
      exact ((Nat.mod_modEq ((y i).val+1) N.val).mul_left' 2).add_right 1
    have hc:((2*(((y i).val+1)%N.val)+1:ℕ):ZMod (N*2).val)=
      ((2*((y i).val+1)+1:ℕ):ZMod (N*2).val):=by
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hm
    simp only [Paper.fineSite,Pi.add_apply,Paper.unitStep,Pi.single_eq_same,hv]
    rw [hc]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring
  · have hx:(y+Paper.unitStep (N:=N) i : Paper.Lattice N) j=y j:=by
      change y j+(Pi.single i (1:ZMod N.val) : Fin 4→ZMod N.val) j=y j
      rw [Pi.single_eq_of_ne (Ne.symm h)]
      exact add_zero _
    have hf:(Paper.unitStep (N:=N*2) i : Paper.Lattice (N*2)) j=0:=by
      change (Pi.single i (1:ZMod (N*2).val):Fin 4→ZMod (N*2).val) j=0
      exact Pi.single_eq_of_ne (Ne.symm h) _
    change ((2*((y+Paper.unitStep (N:=N) i : Paper.Lattice N) j).val+1:ℕ):ZMod (N*2).val)=
      (Paper.fineSite y) j+Paper.unitStep (N:=N*2) i j+Paper.unitStep (N:=N*2) i j
    rw [hx,hf,add_zero,add_zero]
    rfl

theorem actualFirstNativeHardRootStepTwice432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (y:Site N.val)(i:Fin 4):
    (siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN (advance y i)))=
      advance (advance ((siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN y))) i) i:=by
  apply (siteEquiv (N*2) cutF).injective
  rw [Equiv.apply_symm_apply,advance_equal N cutN,actualFirstOddHardSiteTwice432,
    advance_equal (N*2) cutF,advance_equal (N*2) cutF,Equiv.apply_symm_apply]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHardRootStepTwice432

/-! Exact literal first native MID plaquette is ordered four-edge
hard raw path commutator. True hard root advance registration
(hRoot) is supplied by Step05's actual odd-shift geometry. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851
noncomputable section
set_option quotPrecheck false
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
def actualFirstHardRootForMID432(p:Site N.val):Site (N*2).val:=
  (siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN p))

theorem actualFirstRawMIDLinkAtActualRoot432(U:Paper.GaugeField (N*2))(p:Site N.val)(i:Fin 4):
    actualFirstRawMIDConfig432 N cutN U (p,i)=
      sourceConfig (N*2) cutF U (actualFirstHardRootForMID432 N cutF cutN p,i)*
      sourceConfig (N*2) cutF U (advance (actualFirstHardRootForMID432 N cutF cutN p) i,i):=
  actualFirstMIDNativeLinkRead432 N cutF cutN U (p,i)

theorem actualFirstHardRootForMIDAdvance432(p:Site N.val)(i:Fin 4):
  actualFirstHardRootForMID432 N cutF cutN (advance p i)=
    advance (advance (actualFirstHardRootForMID432 N cutF cutN p) i) i:=
  actualFirstNativeHardRootStepTwice432 N cutF cutN p i

theorem actualFirstRawMIDNativeFaceActualPath432(U:Paper.GaugeField (N*2))(p:Site N.val)(i j:Fin 4):
    plaquetteGroup (actualFirstRawMIDConfig432 N cutN U) p i j=
      actualFirstHardPositivePath432 (sourceConfig (N*2) cutF U)
        (actualFirstHardRootForMID432 N cutF cutN p) [i,i,j,j]*
      (actualFirstHardPositivePath432 (sourceConfig (N*2) cutF U)
        (actualFirstHardRootForMID432 N cutF cutN p) [j,j,i,i])⁻¹:=by
  unfold plaquetteGroup
  rw [actualFirstRawMIDLinkAtActualRoot432 N cutF cutN U p i,
    actualFirstRawMIDLinkAtActualRoot432 N cutF cutN U (advance p i) j,
    actualFirstRawMIDLinkAtActualRoot432 N cutF cutN U (advance p j) i,
    actualFirstRawMIDLinkAtActualRoot432 N cutF cutN U p j,
    actualFirstHardRootForMIDAdvance432 N cutF cutN p i,
    actualFirstHardRootForMIDAdvance432 N cutF cutN p j]
  simp only [actualFirstHardPositivePath432]
  group

theorem actualFirstRawMIDNativeFourTileBound432(U:Paper.GaugeField (N*2))(p:Site N.val)(i j:Fin 4):
    let Ur:=sourceConfig (N*2) cutF U
    let x:=actualFirstHardRootForMID432 N cutF cutN p
    chord (plaquetteGroup (actualFirstRawMIDConfig432 N cutN U) p i j)≤
      chord (plaquetteGroup Ur x i j)+
      chord (plaquetteGroup Ur (advance x i) i j)+
      chord (plaquetteGroup Ur (advance x j) i j)+
      chord (plaquetteGroup Ur (advance (advance x i) j) i j):=by
  intro Ur x
  rw [actualFirstRawMIDNativeFaceActualPath432 N cutF cutN]
  exact actualFirstHardSquareFourTileChord432 Ur x i j

theorem actualFirstRawMIDNativeUniformPlaquetteCap432(U:Paper.GaugeField (N*2))(τ:ℝ)
    (hτ:∀x i j,chord (plaquetteGroup (sourceConfig (N*2) cutF U) x i j)≤τ)
    (p:Site N.val)(i j:Fin 4):
    chord (plaquetteGroup (actualFirstRawMIDConfig432 N cutN U) p i j)≤4*τ:=by
  have h:=actualFirstRawMIDNativeFourTileBound432 N cutF cutN U p i j
  dsimp only at h
  have h0:=hτ (actualFirstHardRootForMID432 N cutF cutN p) i j
  have h1:=hτ (advance (actualFirstHardRootForMID432 N cutF cutN p) i) i j
  have h2:=hτ (advance (actualFirstHardRootForMID432 N cutF cutN p) j) i j
  have h3:=hτ (advance (advance (actualFirstHardRootForMID432 N cutF cutN p) i) j) i j
  linarith
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawMIDNativeFaceActualPath432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawMIDNativeFourTileBound432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawMIDNativeUniformPlaquetteCap432
