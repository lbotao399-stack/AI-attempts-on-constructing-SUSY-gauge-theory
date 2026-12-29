import XuGap.ActualNativeRepairWindingCoverPrice948

/-! Long nonwinding complete paths also pay one-dimensional native
cover cost. The charged path must be an actual retained path in
the covered support, not merely a difference of numerical endpoints. -/
namespace XuGap.ActualNativeRepairLongPathCover948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairOwnerPathWinding948
open XuGap.ActualNativeRepairWindingCoordinate948
open XuGap.ActualNativeRepairWindingCoverPrice948
variable {n:ℕ}
noncomputable section

def intervalRead (u:Site n)(i:Fin 4)(sgn:ℤ)(D:ℕ)(k:Fin (D+1)):ZMod n:=
  u i+(sgn:ZMod n)*(k.val:ZMod n)

theorem interval_read_injective (u:Site n)(i:Fin 4)(sgn:ℤ)(D:ℕ)
    (hs:sgn=1∨sgn= -1)(hD:D<n):Function.Injective (intervalRead u i sgn D):=by
  intro a b h
  have h1:(sgn:ZMod n)*(a.val:ZMod n)=(sgn:ZMod n)*(b.val:ZMod n):=add_left_cancel h
  have h2:(a.val:ZMod n)=(b.val:ZMod n):=by
    rcases hs with hsgn|hsgn <;> simpa [hsgn] using h1
  apply Fin.ext
  have h3:=congrArg ZMod.val h2
  rwa [ZMod.val_natCast_of_lt (by omega:a.val<n),ZMod.val_natCast_of_lt (by omega:b.val<n)] at h3

theorem actual_long_path_cover_price (b d:ℕ)(C K:Finset (Site n))
    (hcover:padded b C⊆K.biUnion fun x=>actualSiteBall d x)
    {u v:OwnerSite b C}{l:List Index}(p:OwnerPath b C u v l)
    (i:Fin 4)(sgn:ℤ)(hs:sgn=1∨sgn= -1)(D:ℕ)(hD:D<n)
    (hspan:(D:ℤ)≤sgn*(l.sum i)):
    D+1≤K.card*(2*d+1):=by
  classical
  let I:Finset (ZMod n):=(Finset.univ:Finset (Fin (D+1))).image (intervalRead u.val i sgn D)
  have hsub:I⊆K.biUnion fun x=>projectedBall d x i:=by
    intro z hz
    obtain ⟨k,_,hk⟩:=Finset.mem_image.mp hz
    have hkD:(k.val:ℤ)≤(D:ℤ):=by exact_mod_cast (show k.val≤D by omega)
    have hK:=hkD.trans hspan
    obtain ⟨y,hy⟩:=path_hit_coordinate b C p i sgn hs (k.val:ℤ) (by positivity) hK
    obtain ⟨x,hx,hxy⟩:=Finset.mem_biUnion.mp (hcover y.property)
    refine Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨y.val,hxy,?_⟩⟩
    rw [←hk]
    simpa [intervalRead,Int.cast_mul] using hy
  have hcard:I.card=D+1:=by
    unfold I
    rw [Finset.card_image_of_injective _ (interval_read_injective u.val i sgn D hs hD)]
    simp
  rw [←hcard]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun x _=>projected_ball_card d x i))

end
end XuGap.ActualNativeRepairLongPathCover948

#print axioms XuGap.ActualNativeRepairLongPathCover948.interval_read_injective
#print axioms XuGap.ActualNativeRepairLongPathCover948.actual_long_path_cover_price
