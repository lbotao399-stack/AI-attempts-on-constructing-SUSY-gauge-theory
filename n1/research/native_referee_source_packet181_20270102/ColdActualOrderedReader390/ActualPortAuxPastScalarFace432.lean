import ActualPortTargetRawPastGeometry432
/-! Actual doubled raw plaquette scalar read in the closed past half.
Temporal plaquettes at base N≤t<2N have all their actual links
in PastLink, including adjacent spatial link at wrapped plane 0.
Spatial plaquettes at either boundary plane are allowed. This
is geometry for exact half-local scalar weights, not a fitted
cabin or common normalization assertion. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 650000
variable {N:Side}
theorem actualPortAuxPastRawTemporal432(y:Site (N*2))(hy:N.val≤(y 3).val):
    actualPortTargetPastLink432 (N:=N) (y,3):=by
  unfold actualPortTargetPastLink432
  simp only [if_pos rfl]
  by_cases h:(y 3).val=N.val
  · right
    rw [←ZMod.natCast_zmod_val (y 3),h]
  · left
    by_contra! hc
    have hp:=(y 3).valMinAbs_nonneg_iff.mp hc
    change (y 3).val≤(N.val*2)/2 at hp
    omega
theorem actualPortAuxPastRawSpatial432(y:Site (N*2))(a:Axis)(ha:a≠3)
    (hy:N.val≤(y 3).val∨(y 3).val=0):
    actualPortTargetPastLink432 (N:=N) (y,a):=by
  unfold actualPortTargetPastLink432
  rw [if_neg ha]
  rcases hy with h|h
  · have hh:=actualPortAuxPastRawTemporal432 y h
    unfold actualPortTargetPastLink432 at hh
    simp only [if_pos rfl] at hh
    exact hh.imp le_of_lt id
  · left
    have hv:y 3=0:=(ZMod.val_eq_zero _).mp h
    change (y 3).valMinAbs≤0
    rw [hv,ZMod.valMinAbs_zero]
theorem actualPortAuxPastRawNextSpatial432(y:Site (N*2))(a:Axis)(ha:a≠3)
    (hy:N.val≤(y 3).val):
    actualPortTargetPastLink432 (N:=N) (y+step 3,a):=by
  apply actualPortAuxPastRawSpatial432 _ _ ha
  have hval: (y 3).val+1≤(N*2:Side).val:=by have h:=ZMod.val_lt (y 3);omega
  have hnext:((y+step 3:Site (N*2)) 3)=(((y 3).val+1:ℕ):ZMod (N*2:Side).val):=by
    simp only [Pi.add_apply,step,Pi.single_eq_same]
    rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one]
  rw [hnext]
  by_cases hp:(y 3).val+1=(N*2:Side).val
  · right;rw [hp,ZMod.natCast_self,ZMod.val_zero]
  · left;rw [ZMod.val_natCast_of_lt (by omega)];omega
theorem actualPortAuxPastRawSquareReads432(y:Site (N*2))(i j:Axis)(hij:i≠j)
    (hy:N.val≤(y 3).val∨((y 3).val=0 ∧ i≠3 ∧ j≠3)):
    actualPortTargetPastLink432 (N:=N) (y,i) ∧
    actualPortTargetPastLink432 (N:=N) (y+step i,j) ∧
    actualPortTargetPastLink432 (N:=N) (y,j) ∧
    actualPortTargetPastLink432 (N:=N) (y+step j,i):=by
  have hsp(a:Axis)(ha:a≠3):((y+step a:Site (N*2)) 3) = y 3:=by simp [step,ha,Ne.symm ha]
  rcases hy with h|⟨h,hi,hj⟩
  · have hv (a:Axis):actualPortTargetPastLink432 (N:=N) (y,a):=by
      by_cases ha:a=3
      · subst a;exact actualPortAuxPastRawTemporal432 y h
      · exact actualPortAuxPastRawSpatial432 y a ha (Or.inl h)
    have hs (a b:Axis)(hab:a≠b):actualPortTargetPastLink432 (N:=N) (y+step a,b):=by
      by_cases ha:a=3
      · subst a
        exact actualPortAuxPastRawNextSpatial432 y b (Ne.symm hab) h
      · by_cases hb:b=3
        · subst b;exact actualPortAuxPastRawTemporal432 _ (by rw [hsp a ha];exact h)
        · exact actualPortAuxPastRawSpatial432 _ _ hb (Or.inl (by rw [hsp a ha];exact h))
    exact ⟨hv i,hs i j hij,hv j,hs j i (Ne.symm hij)⟩
  · exact ⟨actualPortAuxPastRawSpatial432 y i hi (Or.inr h),
      actualPortAuxPastRawSpatial432 _ j hj (Or.inr (by rw [hsp i hi];exact h)),
      actualPortAuxPastRawSpatial432 y j hj (Or.inr h),
      actualPortAuxPastRawSpatial432 _ i hi (Or.inr (by rw [hsp j hj];exact h))⟩
end
end Paper
#print axioms Paper.actualPortAuxPastRawTemporal432
#print axioms Paper.actualPortAuxPastRawSpatial432
#print axioms Paper.actualPortAuxPastRawSquareReads432
