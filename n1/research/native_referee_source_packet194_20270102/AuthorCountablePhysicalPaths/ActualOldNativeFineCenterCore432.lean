import OriginalActualGeneratedSeedGeometry851

/-! Exact native parent/fromNativeSite and fineCenter geometry before
repair, extracted from original old replica and repair sources. -/
namespace XuGap.ActualReplicaPlaquette851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def fromNativeSite (x:NativeSite m):Site m:=
  (⟨(x 0).val,ZMod.val_lt _⟩,⟨(x 1).val,ZMod.val_lt _⟩,
   ⟨(x 2).val,ZMod.val_lt _⟩,⟨(x 3).val,ZMod.val_lt _⟩)

theorem fromNativeSiteCoord (x:NativeSite m)(j:Fin 4):
    ((coord (fromNativeSite x) j).val:ZMod m)=x j:=by
  fin_cases j <;> simp [coord,fromNativeSite]

omit [NeZero m] in
theorem siteCoordInjective (x y:Site m)
    (h:∀j,((coord x j).val:ZMod m)=((coord y j).val:ZMod m)):x=y:=by
  have hv (j:Fin 4):coord x j=coord y j:=by
    apply Fin.ext
    have hb:=congrArg ZMod.val (h j)
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (coord x j).isLt,Nat.mod_eq_of_lt (coord y j).isLt] using hb
  rcases x with ⟨x0,x1,x2,x3⟩
  rcases y with ⟨y0,y1,y2,y3⟩
  have h0:x0=y0:=hv 0
  have h1:x1=y1:=hv 1
  have h2:x2=y2:=hv 2
  have h3:x3=y3:=hv 3
  simp [h0,h1,h2,h3]

def physicalParent (L:ℕ)(x:Site n):Site m:=fromNativeSite (nativeCenteredParent L x)

end
end XuGap.ActualReplicaPlaquette851
namespace XuGap.ActualRepairCompatiblePair851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851 ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def fineCenter (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m):Site n:=
  let f (j:Fin 4):Fin n:=⟨L*(coord y j).val,by rw [hn]; exact Nat.mul_lt_mul_of_pos_left (coord y j).isLt hL⟩
  (f 0,f 1,f 2,f 3)

omit [NeZero n] [NeZero m] in
theorem fineCenterCoord (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m)(j:Fin 4):
    (coord (fineCenter L hL hn y) j).val=L*(coord y j).val:=by
  fin_cases j <;> rfl

omit [NeZero n] in
theorem fineCenterParent (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m):
    physicalParent L (fineCenter L hL hn y)=y:=by
  apply siteCoordInjective
  intro j
  unfold physicalParent
  rw [fromNativeSiteCoord]
  unfold nativeCenteredParent
  rw [fineCenterCoord L hL hn]
  have hshift:(L-1)/2<L:=by omega
  rw [Nat.mul_add_div hL,Nat.div_eq_of_lt hshift,add_zero]

end
end XuGap.ActualRepairCompatiblePair851
#print axioms XuGap.ActualReplicaPlaquette851.siteCoordInjective
#print axioms XuGap.ActualRepairCompatiblePair851.fineCenterCoord
#print axioms XuGap.ActualRepairCompatiblePair851.fineCenterParent
