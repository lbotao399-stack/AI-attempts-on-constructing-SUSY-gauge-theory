import Step05ActualFirstRawTiledMIDBox432
import ActualOldCoarseBoxParentRadius432
import Step05ActualFirstRegisteredSelectorDistance432

/-! Exact quotient on physical lifted coordinates, including
negative half-link predecessor. These are the original actual
hardMidParent and nativeCenteredParent, not a commuting signed
hard parent assumption. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstHardParentIntegerLift432(x:Paper.Lattice(N*2))(i:Fin 4)(z:ℤ)
    (hz:x i=(z:ZMod((N*2).val))):
    hardMidParent N x i=(((z-1)/2:ℤ):ZMod N.val):=by
  let u:ℤ:=(x i).val
  have hu:(u:ZMod((N*2).val))=(z:ZMod((N*2).val)):=by
    simpa [u] using hz
  obtain ⟨k,hk⟩:((N*2).val:ℤ)∣z-u:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hu
  have hN:((N*2).val:ℤ)=2*(N.val:ℤ):=by push_cast;ring
  rw [hN] at hk
  have he:u+2*(N.val:ℤ)-1=(z-1)+2*((N.val:ℤ)*(1-k)):=by linarith
  have hdiv:(u+2*(N.val:ℤ)-1)/2=(z-1)/2+(N.val:ℤ)*(1-k):=by
    rw [he,Int.add_mul_ediv_left _ _ (by decide: (2:ℤ)≠0)]
  unfold hardMidParent
  rw [←Int.cast_natCast]
  have hNat:((((x i).val+2*N.val-1)/2:ℕ):ℤ)=
      (u+2*(N.val:ℤ)-1)/2:=by
    rw [Int.ofNat_ediv]
    push_cast [Nat.cast_sub (by have hn:=N.pos;omega)]
    rfl
  rw [hNat,hdiv]
  simp

theorem actualFirstSoftParentIntegerLift432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (x:Site N.val)(i:Fin 4)(z:ℤ)
    (hz:toNativeSite x i=(z:ZMod N.val)):
    nativeCenteredParent (m:=M.val) L x i=
      (((z+(((L-1)/2:ℕ):ℤ))/(L:ℤ)):ZMod M.val):=by
  let u:ℤ:=(coord x i).val
  let c:ℤ:=((L-1)/2:ℕ)
  have hu:(u:ZMod N.val)=(z:ZMod N.val):=by simpa [u,toNativeSite] using hz
  obtain ⟨k,hk⟩:(N.val:ℤ)∣z-u:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hu
  have hN:(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
  rw [hN] at hk
  have he:u+c=z+c+(L:ℤ)*(-(M.val:ℤ)*k):=by linarith
  have hpos:0<(L:ℤ):=by exact_mod_cast hL
  have hdiv:(u+c)/(L:ℤ)=(z+c)/(L:ℤ)-(M.val:ℤ)*k:=by
    rw [he,Int.add_mul_ediv_left _ _ hpos.ne'];ring
  unfold nativeCenteredParent
  rw [←Int.cast_natCast,show
    (((((coord x i).val+(L-1)/2)/L):ℕ):ℤ)=(u+c)/(L:ℤ) by
      exact_mod_cast (Int.ofNat_ediv ((coord x i).val+(L-1)/2) L)]
  simp [hdiv]

/-- The sole raw negative tile offset may move one MID predecessor.
An odd centered box has the exact one-coarse-cell allowance,
independent of L and period. -/
theorem actualFirstSignedTileCenteredOffset432(L:ℤ)(hL:0<L)(h:ℤ)(hodd:L=2*h+1)
    (v e:ℤ)(hv:|v|≤h)(he:-1≤e∧e≤0):
    |(v+e+h)/L|≤1:=by
  apply abs_le.mpr
  obtain ⟨hl,hu⟩:=abs_le.mp hv
  constructor
  · apply (Int.le_ediv_iff_mul_le hL).2
    linarith
  · have hb:v+e+h<L:=by linarith
    have hlt:(v+e+h)/L<1:=(Int.ediv_lt_iff_lt_mul hL).2 (by simpa using hb)
    omega

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHardParentIntegerLift432
