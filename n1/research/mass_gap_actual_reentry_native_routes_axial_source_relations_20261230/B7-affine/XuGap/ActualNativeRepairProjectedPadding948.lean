import XuGap.ActualU03NativeConnectedCoverCard948
import Mathlib.Tactic

/-! Native actual sup-distance instruction buffer BEFORE the coarse
parent projection. Disjoint projected padded supports imply no actual
cross instruction sites within the finite dependence reach. This is
not an independence theorem for unbuffered disjoint sets. -/
noncomputable section
namespace XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
variable {n m:ℕ}

theorem actual_ball_of_lift (b:ℕ)(x:Site n)(r:Index)
    (hr:∀ i, |r i|≤(b:ℤ)):
    torusShift n x r∈actualSiteBall b x:=by
  classical
  let z (i:Fin 4):Fin (2*b+1):=⟨(r i+(b:ℤ)).toNat,by
    have h:=abs_le.mp (hr i)
    have hz:0≤r i+(b:ℤ):=by omega
    have hh:=Int.toNat_of_nonneg hz
    omega⟩
  have hz:actualBoxOffset b z=r:=by
    funext i
    unfold actualBoxOffset z
    have h:=abs_le.mp (hr i)
    have hp:0≤r i+(b:ℤ):=by omega
    rw [Int.toNat_of_nonneg hp]
    omega
  unfold actualSiteBall
  exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,by rw [hz]⟩

theorem actual_lift_of_ball (b:ℕ)(x y:Site n)(h:y∈actualSiteBall b x):
    ∃ r:Index,torusShift n x r=y ∧ ∀ i,|r i|≤(b:ℤ):=by
  classical
  unfold actualSiteBall at h
  obtain ⟨z,_,hz⟩:=Finset.mem_image.mp h
  refine ⟨actualBoxOffset b z,hz,?_⟩
  intro i
  unfold actualBoxOffset
  apply abs_le.mpr
  have hlt: (z i).val<2*b+1:=(z i).isLt
  omega

theorem actual_ball_self (b:ℕ)(x:Site n):x∈actualSiteBall b x:=by
  have h:=actual_ball_of_lift b x (0:Index) (fun i=>by simp)
  rwa [torusShift_zero] at h

def padded (c:ℕ)(S:Finset (Site n)):Finset (Site n):=
  S.biUnion fun x=>actualSiteBall c x

theorem actual_padding_self (c:ℕ)(S:Finset (Site n))(x:Site n)(hx:x∈S):x∈padded c S:=by
  classical
  exact Finset.mem_biUnion.mpr ⟨x,hx,actual_ball_self c x⟩

theorem actual_projected_padding_hits (c:ℕ)(p:Site n→Site m)(S T:Finset (Site n))
    (x y:Site n)(hx:x∈S)(hy:y∈T)(r:Index)
    (hr:torusShift n x r=y)(hb:∀ i,|r i|≤(c:ℤ)):
    ¬Disjoint ((padded c S).image p) ((padded c T).image p):=by
  classical
  have hYS:y∈padded c S:=Finset.mem_biUnion.mpr ⟨x,hx,by rw [←hr]; exact actual_ball_of_lift c x r hb⟩
  have hYT:=actual_padding_self c T y hy
  intro hd
  exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem p hYS) (Finset.mem_image_of_mem p hYT)

theorem actual_projected_padding_separated (c:ℕ)(p:Site n→Site m)(S T:Finset (Site n))
    (hd:Disjoint ((padded c S).image p) ((padded c T).image p)):
    ∀ x∈S,∀ y∈T,∀ r:Index,torusShift n x r=y→∃ i,(c:ℤ) < |r i|:=by
  classical
  intro x hx y hy r hr
  by_contra h
  push_neg at h
  exact actual_projected_padding_hits c p S T x y hx hy r hr h hd

/-- Native balls that meet give a true lifted connecting displacement
with each coordinate bounded by the sum of their radii. -/
theorem actual_ball_overlap_lift (b d:ℕ)(x y z:Site n)
    (hx:z∈actualSiteBall b x)(hy:z∈actualSiteBall d y):
    ∃ r:Index,torusShift n x r=y ∧ ∀ i,|r i|≤((b:ℤ)+d):=by
  obtain ⟨r,hr,hb⟩:=actual_lift_of_ball b x z hx
  obtain ⟨s,hs,hd⟩:=actual_lift_of_ball d y z hy
  refine ⟨r-s,?_,?_⟩
  · calc
      _=torusShift n (torusShift n x r) (-s):=by rw [torusShift_add,sub_eq_add_neg]
      _=torusShift n (torusShift n y s) (-s):=by rw [hr,hs]
      _=y:=by rw [torusShift_add,add_neg_cancel,torusShift_zero]
  · intro i
    change |r i-s i|≤(b:ℤ)+d
    have hh:|r i-s i|≤|r i|+|s i|:=by
      simpa using (abs_sub_le (r i) (0:ℤ) (s i))
    exact hh.trans (add_le_add (hb i) (hd i))

theorem actual_separated_component_pads (b d:ℕ)(S T:Finset (Site n))
    (hd:∀ x∈S,∀ y∈T,∀ r:Index,torusShift n x r=y→∃ i,(b:ℤ)+d < |r i|):
    Disjoint (padded b S) (padded d T):=by
  classical
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨x,hx,hbx⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨y,hy,hdy⟩:=Finset.mem_biUnion.mp hy
  obtain ⟨r,hr,hbr⟩:=actual_ball_overlap_lift b d x y z hbx hdy
  obtain ⟨i,h⟩:=hd x hx y hy r hr
  exact (not_lt_of_ge (hbr i)) h

end XuGap.ActualNativeRepairProjectedPadding948
end
#print axioms XuGap.ActualNativeRepairProjectedPadding948.actual_ball_of_lift
#print axioms XuGap.ActualNativeRepairProjectedPadding948.actual_lift_of_ball
#print axioms XuGap.ActualNativeRepairProjectedPadding948.actual_projected_padding_hits
#print axioms XuGap.ActualNativeRepairProjectedPadding948.actual_projected_padding_separated

#print axioms XuGap.ActualNativeRepairProjectedPadding948.actual_ball_overlap_lift
#print axioms XuGap.ActualNativeRepairProjectedPadding948.actual_separated_component_pads
