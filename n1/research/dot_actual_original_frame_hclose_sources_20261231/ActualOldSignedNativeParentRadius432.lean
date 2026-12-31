import ActualOldSignedPhysicalOrientedAnchor432
import ActualOldNativeSignedAPStoredSeam432
import OriginalActualNativeOwnerFineCount851
import OriginalActualGeneratedSeedGeometry851

/-! Exact signed old oriented chart parent and native coarse metric. Odd
centered cell offset lies in [−c,c], preserved by coordinate reflection.
No substitution of physical lower stored face for oriented anchor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeOwnerFineCount851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432

theorem actualOldSignedOrientedCoord432(cut:Paper.Lattice N)(h:H)(x:Site N.val)(i:Fin 4):
    toNativeSite (actualOldSignedNativeOrientedStart432 cut h x) (h.1 i)=
      if h.2 i then toNativeSite x i else -toNativeSite x i:=by
  simp only [toNativeSite,←finEquiv_cast]
  change actualOldNativeAPCoord432 (actualOldSignedNativeOrientedStart432 cut h x) (h.1 i)=
    if h.2 i then actualOldNativeAPCoord432 x i else -actualOldNativeAPCoord432 x i
  rw [actualOldNativeAPCoordPaper432 cut,actualOldNativeAPCoordPaper432 cut]
  by_cases hi:h.2 i <;>
    simp [actualOldSignedNativeOrientedStart432,actualFirstSignedMidSiteAt432,
      actualFirstSignedSite432,hi,Pi.add_apply,Pi.sub_apply] <;> abel

def actualOldNativeSignedCoord432{m:ℕ}(h:H)(x:NativeSite m):NativeSite m:=
  fun j=>if h.2 (h.1.symm j) then x (h.1.symm j) else -x (h.1.symm j)

theorem actualOldNativeSignedCoordRead432(cut:Paper.Lattice N)(h:H)(x:Site N.val):
    toNativeSite (actualOldSignedNativeOrientedStart432 cut h x)=
      actualOldNativeSignedCoord432 h (toNativeSite x):=by
  funext j
  obtain ⟨i,rfl⟩:=h.1.surjective j
  simpa [actualOldNativeSignedCoord432] using actualOldSignedOrientedCoord432 cut h x i

theorem actualOldNativeSignedDistUpper432{m:ℕ}[NeZero m](h:H)(x y:NativeSite m):
    nativeSupDist (actualOldNativeSignedCoord432 h x) (actualOldNativeSignedCoord432 h y)
      ≤nativeSupDist x y:=by
  obtain ⟨r,hr,hR⟩:=nativeSupSpec x y
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨fun j=>if h.2 (h.1.symm j) then r (h.1.symm j) else -r (h.1.symm j),?_,?_⟩
  · funext j
    have hh:=congrFun hr (h.1.symm j)
    simp only [torusShift] at hh ⊢
    by_cases hj:h.2 (h.1.symm j)
    · simpa [actualOldNativeSignedCoord432,hj] using hh
    · simp [actualOldNativeSignedCoord432,hj,Int.cast_neg,←hh]
      abel
  · intro j
    by_cases hj:h.2 (h.1.symm j) <;> simpa [hj,abs_neg] using hR (h.1.symm j)

/-- Centered quotient after a true lifted signed coordinate. The exact
integer relation modulo N=L M preserves the parent modulo M. -/
theorem actualOldCenteredParentLiftCoord432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (x:Site N.val)(i:Fin 4)(u:ℤ)
    (hu:toNativeSite x i=(u:ZMod N.val)):
    nativeCenteredParent (m:=M.val) L x i=
      ((u+(((L-1)/2:ℕ):ℤ))/(L:ℤ):ZMod M.val):=by
  let v:ℤ:=(coord x i).val
  let c:ℤ:=((L-1)/2:ℕ)
  obtain ⟨k,hk⟩: (N.val:ℤ)∣u-v:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa [toNativeSite,v] using hu.symm)
  have hN:(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
  rw [hN] at hk
  have he:v+c=u+c+(L:ℤ)*(-(M.val:ℤ)*k):=by linarith
  have hp:0<(L:ℤ):=by exact_mod_cast hL
  have hdiv:(v+c)/(L:ℤ)=(u+c)/(L:ℤ)-(M.val:ℤ)*k:=by
    rw [he,Int.add_mul_ediv_left _ _ hp.ne']
    ring
  change (((((coord x i).val+(L-1)/2)/L):ℕ):ZMod M.val)=_
  rw [←Int.cast_natCast,show (((((coord x i).val+(L-1)/2)/L):ℕ):ℤ)=(v+c)/(L:ℤ) by
    exact_mod_cast (Int.ofNat_ediv ((coord x i).val+(L-1)/2) L)]
  rw [hdiv]
  simp [c,Int.cast_sub,Int.cast_mul]

theorem actualOldCenteredQuotientNeg432(L:ℕ)(hL:0<L)
    (hodd:2*((L-1)/2)=L-1)(v:ℤ):
    (-v+(((L-1)/2:ℕ):ℤ))/(L:ℤ)=-((v+(((L-1)/2:ℕ):ℤ))/(L:ℤ)):=by
  let c:ℤ:=((L-1)/2:ℕ)
  let l:ℤ:=L
  have hl:0<l:=by exact_mod_cast hL
  have hc:2*c=l-1:=by
    have h:=hodd
    omega
  let q:ℤ:=(v+c)/l
  have hr0:0≤(v+c)%l:=Int.emod_nonneg _ hl.ne'
  have hr1:(v+c)%l<l:=Int.emod_lt_of_pos _ hl
  have hv:(v+c)%l+l*q=v+c:=Int.emod_add_ediv _ _
  have hlo: (-q)*l≤-v+c:=by nlinarith
  have hhi:-v+c<(-q+1)*l:=by nlinarith
  have h1:-q≤(-v+c)/l:=(Int.le_ediv_iff_mul_le hl).mpr hlo
  have h2:(-v+c)/l< -q+1:=(Int.ediv_lt_iff_lt_mul hl).mpr hhi
  change (-v+c)/l=-q
  omega

theorem actualOldSignedNativeCenteredParent432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (hodd:2*((L-1)/2)=L-1)(cut:Paper.Lattice N)(h:H)(x:Site N.val):
    nativeCenteredParent (m:=M.val) L (actualOldSignedNativeOrientedStart432 cut h x)=
      actualOldNativeSignedCoord432 h (nativeCenteredParent (m:=M.val) L x):=by
  funext j
  obtain ⟨i,rfl⟩:=h.1.surjective j
  let v:ℤ:=(coord x i).val
  have hor:=actualOldSignedOrientedCoord432 cut h x i
  by_cases hi:h.2 i
  · have hu:toNativeSite (actualOldSignedNativeOrientedStart432 cut h x) (h.1 i)=
      (v:ZMod N.val):=by simpa [hi,v,toNativeSite] using hor
    rw [actualOldCenteredParentLiftCoord432 L hL hNM _ _ v hu]
    simp [actualOldNativeSignedCoord432,hi,←actualOldCenteredParentLiftCoord432 L hL hNM x i v (by simp [v,toNativeSite])]
  · have hu:toNativeSite (actualOldSignedNativeOrientedStart432 cut h x) (h.1 i)=
      ((-v):ZMod N.val):=by simpa [hi,v,toNativeSite,Int.cast_neg] using hor
    rw [actualOldCenteredParentLiftCoord432 L hL hNM _ _ (-v) hu,actualOldCenteredQuotientNeg432 L hL hodd]
    simp [actualOldNativeSignedCoord432,hi,Int.cast_neg,←actualOldCenteredParentLiftCoord432 L hL hNM x i v (by simp [v,toNativeSite])]

end
end Step17Source.Occupied.Marked
