import XuGap.ActualNativeRepairOwnerPathWinding948

/-! A genuine winding route passes through every residue of at least
one native coordinate. This is an actual support statement, independent
of how many repeated path labels or physical marks are counted. -/
namespace XuGap.ActualNativeRepairWindingCoordinate948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairOwnerPathWinding948
variable {n:ℕ}
noncomputable section

theorem path_endpoint (b:ℕ)(C:Finset (Site n)){u v:OwnerSite b C}{l:List Index}
    (p:OwnerPath b C u v l):torusShift n u.val l.sum=v.val:=by
  induction p with
  | nil u=>exact torusShift_zero _ _
  | @cons u v w e l he _ _ ih=>rw [List.sum_cons,←torusShift_add,he,ih]

theorem path_hit_coordinate (b:ℕ)(C:Finset (Site n))
    {u v:OwnerSite b C}{l:List Index}(p:OwnerPath b C u v l)
    (i:Fin 4)(sgn:ℤ)(hsgn:sgn=1∨sgn= -1)(k:ℤ)
    (hk:0≤k)(hkl:k≤sgn*(l.sum i)):
    ∃ y:OwnerSite b C,y.val i=u.val i+((sgn*k:ℤ):ZMod n):=by
  induction p generalizing k with
  | nil u=>
    have h0:k=0:=by simpa using (le_antisymm (by simpa using hkl : k≤0) hk)
    exact ⟨u,by simp [h0]⟩
  | @cons u v w e l he hb _ ih=>
    by_cases h0:k=0
    · exact ⟨u,by simp [h0]⟩
    · let j:=k-sgn*e i
      have hh:=abs_le.mp (hb i)
      have hj:0≤j:=by
        dsimp [j]
        rcases hsgn with h|h <;> rw [h] <;> omega
      have hjl:j≤sgn*(l.sum i):=by
        change k≤sgn*(e i+l.sum i) at hkl
        dsimp [j]
        rcases hsgn with h|h
        · rw [h] at hkl ⊢; omega
        · rw [h] at hkl ⊢; omega
      obtain ⟨y,hy⟩:=ih j hj hjl
      refine ⟨y,?_⟩
      have hv:v.val i=u.val i+(e i:ZMod n):=(congrFun he i).symm
      have heq:e i+sgn*j=sgn*k:=by
        dsimp [j]
        rcases hsgn with h|h <;> rw [h] <;> ring
      rw [hy,hv,add_assoc,←Int.cast_add,heq]

theorem winding_coord_size (b:ℕ)(C:Finset (Site n))(u:OwnerSite b C)
    (l:List Index)(p:OwnerPath b C u u l)(hne:l.sum≠0):
    ∃ i:Fin 4,∃ sgn:ℤ,(sgn=1∨sgn= -1) ∧ (n:ℤ)≤sgn*(l.sum i):=by
  classical
  have hex:∃ i:Fin 4,l.sum i≠0:=by
    apply Classical.byContradiction
    intro h
    apply hne
    funext i
    exact not_ne_iff.mp (fun hi=>h ⟨i,hi⟩)
  obtain ⟨i,hi⟩:=hex
  have h:=path_endpoint b C p
  have hz:(l.sum i:ZMod n)=0:=by
    have hh:=congrFun h i
    change u.val i+(l.sum i:ZMod n)=u.val i at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  obtain ⟨a,ha⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hz
  have ha0:a≠0:=by intro h0; apply hi; rw [ha,h0,mul_zero]
  have hsize:n≤(l.sum i).natAbs:=by
    rw [ha,Int.natAbs_mul,Int.natAbs_ofNat]
    exact Nat.le_mul_of_pos_right n (by omega)
  by_cases hpos:0≤l.sum i
  · exact ⟨i,1,Or.inl rfl,by omega⟩
  · exact ⟨i,-1,Or.inr rfl,by omega⟩

variable [NeZero n]

theorem actual_winding_coordinate_surjective (b:ℕ)(C:Finset (Site n))
    (u:OwnerSite b C)(l:List Index)(p:OwnerPath b C u u l)(hne:l.sum≠0):
    ∃ i:Fin 4,∀ z:ZMod n,∃ y:OwnerSite b C,y.val i=z:=by
  obtain ⟨i,s,hs,hsize⟩:=winding_coord_size b C u l p hne
  refine ⟨i,?_⟩
  intro z
  let t:ZMod n:=(s:ZMod n)*(z-u.val i)
  let k:ℤ:=t.val
  have hk:0≤k:=by dsimp [k]; positivity
  have hkn:k<(n:ℤ):=by dsimp [k]; exact_mod_cast ZMod.val_lt t
  obtain ⟨y,hy⟩:=path_hit_coordinate b C p i s hs k hk (hkn.le.trans hsize)
  refine ⟨y,?_⟩
  have hcast:(k:ZMod n)=t:=by
    change ((t.val:ℤ):ZMod n)=t
    simp
  rw [hy,Int.cast_mul,hcast]
  dsimp [t]
  rcases hs with h|h <;> simp [h]

end
end XuGap.ActualNativeRepairWindingCoordinate948

#print axioms XuGap.ActualNativeRepairWindingCoordinate948.path_endpoint
#print axioms XuGap.ActualNativeRepairWindingCoordinate948.path_hit_coordinate
#print axioms XuGap.ActualNativeRepairWindingCoordinate948.winding_coord_size
#print axioms XuGap.ActualNativeRepairWindingCoordinate948.actual_winding_coordinate_surjective
