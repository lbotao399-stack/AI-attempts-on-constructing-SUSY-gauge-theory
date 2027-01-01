import ActualOrdinaryA0NativeStationaryRectangle432

/-! Native same original physical rectangle root/relative incidence,
with actual coarse centered root and all genuine lifted rectangles.
No torus shortest lift, no volume, even if the rectangle wraps.
Original exact source ActualOrdinaryPhysicalRectangleRootIncidence432
external Paper bridge separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)

abbrev ActualA0NativePhysicalRectangleRootFiber432(e:A0NativeSite432 N):Type:=
  {yr:A0NativeSite432 M×ActualA0NativeStationaryRectangle432 step//
    (fun k=>actualA0NativeCenteredRootSite432 step yr.1 k+
      (actualA0NativeStationaryRectangleLift432 step yr.2 k:ZMod N.val))=e}

local notation "Fiber" e=>ActualA0NativePhysicalRectangleRootFiber432 (M:=M) step e
local notation "P"=>actualA0NativeStationaryPatchRadius432 step

instance (e:A0NativeSite432 N):Fintype (Fiber e):=Fintype.ofFinite _

omit hNM in
theorem actualA0NativeRectangleRootIntEquality432(e:A0NativeSite432 N)
    (a b:Fiber e)(k:Fin 4):
    (((step.L:ℤ)*(a.val.1 k).val+(((step.L-1)/2:ℕ):ℤ)+
      (a.val.2 k).val-(P:ℤ)):ZMod N.val)=
    (((step.L:ℤ)*(b.val.1 k).val+(((step.L-1)/2:ℕ):ℤ)+
      (b.val.2 k).val-(P:ℤ)):ZMod N.val):=by
  have he:=congrFun (a.property.trans b.property.symm) k
  simp only [actualA0NativeCenteredRootSite432,actualA0NativeStationaryRectangleLift432,
    Nat.cast_add,Nat.cast_mul,Int.cast_sub,Int.cast_natCast] at he
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  linear_combination he

include hNM

theorem actualA0NativeRectangleRootResidueCoord432(e:A0NativeSite432 N)
    (a b:Fiber e)(k:Fin 4):
    (a.val.2 k).val%step.L=(b.val.2 k).val%step.L:=by
  let L:ℤ:=step.L
  let y:ℤ:=(a.val.1 k).val
  let y':ℤ:=(b.val.1 k).val
  let r:ℤ:=(a.val.2 k).val
  let r':ℤ:=(b.val.2 k).val
  let C:ℤ:=(((step.L-1)/2:ℕ):ℤ)
  let R:ℤ:=P
  have hInt:((L*y+C+r-R:ℤ):ZMod N.val)=((L*y'+C+r'-R:ℤ):ZMod N.val):=
    by simpa only [L,y,y',r,r',C,R,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
      actualA0NativeRectangleRootIntEquality432 step e a b k
  obtain ⟨q,hq⟩: (N.val:ℤ)∣(L*y'+C+r'-R)-(L*y+C+r-R):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hInt
  have hN:(N.val:ℤ)=L*(M.val:ℤ):=by dsimp [L];exact_mod_cast hNM
  have hdiv:L∣r'-r:=by
    refine ⟨(M.val:ℤ)*q-(y'-y),?_⟩
    rw [hN] at hq
    linear_combination hq
  have hmod:r%L=r'%L:=(Int.modEq_iff_dvd.mpr hdiv)
  unfold L r r' at hmod
  exact_mod_cast hmod

theorem actualA0NativeRectangleRootSameRelativeCoord432(e:A0NativeSite432 N)
    (a b:Fiber e)(k:Fin 4)
    (hr:(a.val.2 k).val=(b.val.2 k).val):a.val.1 k=b.val.1 k:=by
  let L:ℤ:=step.L
  let y:ℤ:=(a.val.1 k).val
  let y':ℤ:=(b.val.1 k).val
  let r:ℤ:=(a.val.2 k).val
  let C:ℤ:=(((step.L-1)/2:ℕ):ℤ)
  let R:ℤ:=P
  have hInt:((L*y+C+r-R:ℤ):ZMod N.val)=((L*y'+C+r-R:ℤ):ZMod N.val):=by
    simpa only [L,y,y',r,C,R,hr,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
      actualA0NativeRectangleRootIntEquality432 step e a b k
  obtain ⟨q,hq⟩: (N.val:ℤ)∣(L*y'+C+r-R)-(L*y+C+r-R):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hInt
  have hN:(N.val:ℤ)=L*(M.val:ℤ):=by dsimp [L];exact_mod_cast hNM
  have hL:L≠0:=by dsimp [L];exact_mod_cast step.hL.ne'
  have hcancel:y'-y=(M.val:ℤ)*q:=by
    apply mul_left_cancel₀ hL
    rw [hN] at hq
    linear_combination hq
  have hdiv:(M.val:ℤ)∣y'-y:=⟨q,hcancel⟩
  have hcast:((y:ℤ):ZMod M.val)=((y':ℤ):ZMod M.val):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdiv
  simpa [y,y',ZMod.natCast_zmod_val] using hcast

/-- Exactly the original relative quotient digit tuple; the
remainder is fixed by the actual physical e and coarse stride. -/
def actualA0NativePhysicalRectangleRootFiberEmbedding432(e:A0NativeSite432 N):
    (Fiber e) ↪ (Fin 4→Fin ((2*P)/step.L+1)) where
  toFun a k:=⟨(a.val.2 k).val/step.L,by
    have h:=(a.val.2 k).isLt
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
  inj':=by
    intro a b h
    apply Subtype.ext
    have hr:∀k,(a.val.2 k).val=(b.val.2 k).val:=by
      intro k
      have hq:=congrArg Fin.val (congrFun h k)
      have hR:=actualA0NativeRectangleRootResidueCoord432 step hNM e a b k
      have h1:=Nat.mod_add_div (a.val.2 k).val step.L
      have h2:=Nat.mod_add_div (b.val.2 k).val step.L
      change (a.val.2 k).val/step.L=(b.val.2 k).val/step.L at hq
      rw [hq,hR] at h1
      omega
    apply Prod.ext
    · funext k
      exact actualA0NativeRectangleRootSameRelativeCoord432 step hNM e a b k (hr k)
    · funext k;exact Fin.ext (hr k)

theorem actualA0NativePhysicalRectangleRootIncidence432(e:A0NativeSite432 N):
    Fintype.card (Fiber e)≤((2*P)/step.L+1)^4:=by
  have h:=Fintype.card_le_of_injective
    (actualA0NativePhysicalRectangleRootFiberEmbedding432 step hNM e)
    (actualA0NativePhysicalRectangleRootFiberEmbedding432 step hNM e).injective
  simpa [Fintype.card_fun] using h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0NativeRectangleRootResidueCoord432
#print axioms Step17Source.Occupied.Marked.actualA0NativeRectangleRootSameRelativeCoord432
#print axioms Step17Source.Occupied.Marked.actualA0NativePhysicalRectangleRootIncidence432
