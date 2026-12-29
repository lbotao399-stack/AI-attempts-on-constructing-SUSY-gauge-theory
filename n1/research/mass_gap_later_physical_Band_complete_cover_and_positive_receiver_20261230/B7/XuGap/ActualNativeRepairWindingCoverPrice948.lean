import XuGap.ActualNativeRepairWindingCoordinate948

/-! True winding cannot be hidden by a compact cover of its complete
physical owner. Projecting only one coordinate of each original native
d-ball gives the sharp n/(2d+1) cover price, rather than a volume count. -/
namespace XuGap.ActualNativeRepairWindingCoverPrice948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairOwnerPathWinding948
open XuGap.ActualNativeRepairWindingCoordinate948
variable {n:ℕ} [NeZero n]
noncomputable section

def projectedBall (d:ℕ)(x:Site n)(i:Fin 4):Finset (ZMod n):=
  (actualSiteBall d x).image fun y=>y i

omit [NeZero n] in
theorem projected_ball_card (d:ℕ)(x:Site n)(i:Fin 4):
    (projectedBall d x i).card≤2*d+1:=by
  classical
  let Q:Finset (ZMod n):=(Finset.univ:Finset (Fin (2*d+1))).image
    (fun k=>x i+((k.val:ℤ)-(d:ℤ):ℤ))
  have hsub:projectedBall d x i⊆Q:=by
    intro z hz
    obtain ⟨y,hy,hyz⟩:=Finset.mem_image.mp hz
    obtain ⟨r,hr,hbr⟩:=actual_lift_of_ball d x y hy
    have hi:=abs_le.mp (hbr i)
    let k:Fin (2*d+1):=⟨(r i+(d:ℤ)).toNat,by
      have hp:0≤r i+(d:ℤ):=by omega
      have hh:=Int.toNat_of_nonneg hp
      omega⟩
    have he:(k.val:ℤ)-(d:ℤ)=r i:=by
      unfold k
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
    rw [he,←hyz,←hr]
    rfl
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans_eq (by simp [Fintype.card_fin]))

theorem actual_winding_cover_price (b d:ℕ)(C K:Finset (Site n))
    (hcover:padded b C⊆K.biUnion fun x=>actualSiteBall d x)
    (u:OwnerSite b C)(l:List Index)(p:OwnerPath b C u u l)(hne:l.sum≠0):
    n≤K.card*(2*d+1):=by
  classical
  obtain ⟨i,hi⟩:=actual_winding_coordinate_surjective b C u l p hne
  have hfull:(Finset.univ:Finset (ZMod n))⊆K.biUnion fun x=>projectedBall d x i:=by
    intro z _
    obtain ⟨y,hy⟩:=hi z
    obtain ⟨x,hx,hxy⟩:=Finset.mem_biUnion.mp (hcover y.property)
    refine Finset.mem_biUnion.mpr ⟨x,hx,?_⟩
    exact Finset.mem_image.mpr ⟨y.val,hxy,hy⟩
  have hcard:= (Finset.card_le_card hfull).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun x _=>projected_ball_card d x i))
  simpa [ZMod.card] using hcard

end
end XuGap.ActualNativeRepairWindingCoverPrice948

#print axioms XuGap.ActualNativeRepairWindingCoverPrice948.projected_ball_card
#print axioms XuGap.ActualNativeRepairWindingCoverPrice948.actual_winding_cover_price
