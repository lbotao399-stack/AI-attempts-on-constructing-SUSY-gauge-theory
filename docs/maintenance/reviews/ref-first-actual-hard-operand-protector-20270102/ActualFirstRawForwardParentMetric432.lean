import Step05ActualFirstRawCompoundResidue432

/-! Forward physical signed raw -> true centered coarse parent
distance. Companion to the existing inverse shell bound. Uses the
actual odd hard child and same cut residue, no naïve even-stride
parent or unlifted periodic differences. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstRawForwardParentMetric432
    (hL:0<L)(hNM:N.val=L*M.val)(x y:Paper.Lattice(N*2)):
    nativeSupDist (compoundNativeParent N M L cutN x) (compoundNativeParent N M L cutN y)
      ≤nativeSupDist x y/(2*L)+1:=by
  classical
  let p:=compoundNativeParent N M L cutN x
  let q:=compoundNativeParent N M L cutN y
  let u:=actualFirstRawCompoundResidue432 N L cutN x
  let v:=actualFirstRawCompoundResidue432 N L cutN y
  let o:=actualFirstRawCompoundOrigin432 N L cutN
  let d:=nativeSupDist x y
  obtain ⟨w,hw,hbound⟩:=nativeSupSpec x y
  have he:∀a:Fin 4,∃k:ℤ,
      2*(L:ℤ)*((p a).val:ℤ)+u a+w a-
        (2*(L:ℤ)*((q a).val:ℤ)+v a)=((N*2).val:ℤ)*k:=by
    intro a
    have hh:=congrFun hw a
    change x a+(w a:ZMod(N*2).val)=y a at hh
    rw [actualFirstRawCompoundResidueCoord432 N M L cutN hL hNM x a,
        actualFirstRawCompoundResidueCoord432 N M L cutN hL hNM y a] at hh
    have hz:((2*(L:ℤ)*((p a).val:ℤ)+u a+w a:ℤ):ZMod(N*2).val)=
      ((2*(L:ℤ)*((q a).val:ℤ)+v a:ℤ):ZMod(N*2).val):=by
      push_cast at hh ⊢
      dsimp [p,q,u,v,o]
      linear_combination hh
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz
  choose k hk using he
  let z:Fin 4→ℤ:=fun a=>((q a).val:ℤ)-((p a).val:ℤ)+(M.val:ℤ)*k a
  have hshift:torusShift p z=q:=by
    funext a
    simp [torusShift,z,ZMod.natCast_zmod_val]
  have hN2:(N*2).val=2*N.val:=by change N.val*2=2*N.val;omega
  have hNM':(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
  have hZeq:∀a,2*(L:ℤ)*z a=w a+u a-v a:=by
    intro a
    have h:=hk a
    rw [hN2] at h
    push_cast at h
    dsimp [z]
    nlinarith [h,hNM']
  have hZ:∀a,|z a|≤((d/(2*L)+1:ℕ):ℤ):=by
    intro a
    have hu:=actualFirstRawCompoundResidueBound432 N L cutN hL x a
    have hv:=actualFirstRawCompoundResidueBound432 N L cutN hL y a
    have hw0:=abs_le.mp (hbound a)
    have hh:=hZeq a
    have hpos:0<(2*L) := by positivity
    have hd:=Nat.mod_add_div d (2*L)
    have hb:=Nat.mod_lt d hpos
    have hdc:((d%(2*L):ℕ):ℤ)+2*(L:ℤ)*((d/(2*L):ℕ):ℤ)=(d:ℤ):=by exact_mod_cast hd
    have hbc:((d%(2*L):ℕ):ℤ)<2*(L:ℤ):=by exact_mod_cast hb
    have hL':0<(L:ℤ):=by exact_mod_cast hL
    apply abs_le.mpr
    push_cast
    constructor
    · by_contra! hbad
      have hbad':z a≤-((d/(2*L):ℕ):ℤ)-2:=by omega
      nlinarith [mul_le_mul_of_nonneg_left hbad' (show 0≤2*(L:ℤ) by positivity)]
    · by_contra! hbad
      have hbad':((d/(2*L):ℕ):ℤ)+2≤z a:=by omega
      nlinarith [mul_le_mul_of_nonneg_left hbad' (show 0≤2*(L:ℤ) by positivity)]
  unfold nativeSupDist
  exact Nat.find_min' _ ⟨z,hshift,hZ⟩

end Step17Source.Occupied.HardTwo
