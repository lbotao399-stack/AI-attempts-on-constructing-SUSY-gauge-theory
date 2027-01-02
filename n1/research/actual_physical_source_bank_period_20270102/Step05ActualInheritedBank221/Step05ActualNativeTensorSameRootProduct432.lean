import Step05ActualNativeTensorBridgeGlue432

/-! A product of actual numbered leaf tensors on the same physical
root. The two disjoint coordinate rosters can be grouped without
identifying labels. Rooted mass multiplies; a single pinned leg is
charged once in its own factor, all other marks use the rooted cap.
This is the contraction used in literal prior monomials and in the
Wilson/ell squared curvature row. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R U V:Type}[Fintype R][Fintype U][Fintype V]

theorem rawTopNativeSameRootProductCap432(T:R→U→ℝ)(H:R→V→ℝ)
    (w:R→U→ℝ)(v:R→V→ℝ)(hw:∀r u,0≤w r u)(hv:∀r a,0≤v r a)
    (A B:ℝ)(hA:0≤A)(hB:0≤B)
    (hT:∀r,∑u:U,w r u*|T r u|≤A)(hH:∀r,∑a:V,v r a*|H r a|≤B)(r:R):
    ∑u:U,∑a:V,(w r u*v r a)*|T r u*H r a|≤A*B:=by
  have he:(∑u:U,∑a:V,(w r u*v r a)*|T r u*H r a|)=
      (∑u:U,w r u*|T r u|)*(∑a:V,v r a*|H r a|):=by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _=>by rw [abs_mul];ring)
  rw [he]
  exact mul_le_mul (hT r) (hH r) (Finset.sum_nonneg fun a _=>mul_nonneg (hv r a) (abs_nonneg _)) hA

theorem rawTopNativeSameRootProductPinnedLeft432(T:R→U→ℝ)(H:R→V→ℝ)
    (w:R→U→ℝ)(v:R→V→ℝ)(P:U→Prop)[DecidablePred P]
    (hw:∀r u,0≤w r u)(hv:∀r a,0≤v r a)
    (A B:ℝ)(hB:0≤B)
    (hT:(∑r:R,∑u:U,if P u then w r u*|T r u| else 0)≤A)
    (hH:∀r,∑a:V,v r a*|H r a|≤B):
    (∑r:R,∑u:U,∑a:V,if P u then (w r u*v r a)*|T r u*H r a| else 0)≤A*B:=by
  calc
    _=∑r:R,∑u:U,(if P u then w r u*|T r u| else 0)*(∑a:V,v r a*|H r a|):=by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h:P u <;> simp [h,abs_mul] <;> ring
    _≤∑r:R,∑u:U,(if P u then w r u*|T r u| else 0)*B:=by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left (hH r)
      by_cases h:P u
      · rw [if_pos h]
        exact mul_nonneg (hw r u) (abs_nonneg _)
      · simp [h]
    _=(∑r:R,∑u:U,if P u then w r u*|T r u| else 0)*B:=by simp_rw [Finset.sum_mul]
    _≤A*B:=mul_le_mul_of_nonneg_right hT hB
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSameRootProductCap432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSameRootProductPinnedLeft432
