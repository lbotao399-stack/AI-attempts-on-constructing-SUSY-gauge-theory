import XuGap.ActualNativeRepairSimpleRoutes948

/-! The genuinely relevant winding radius counts MARKS, not all
sites of the padded repair owner. Each mark-edge contributes one
bounded sup displacement, regardless of the interior tree path. -/
namespace XuGap.ActualNativeRepairMarkRadius948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairComponentRoutes948
variable {n:ℕ}
noncomputable section

theorem mark_join_symmetric (b:ℕ)(S:Finset (Site n)):Symmetric (markJoin b S):=by
  intro x y h
  obtain ⟨hx,hy,r,hr,hb⟩:=h
  refine ⟨hy,hx,-r,?_,?_⟩
  · rw [←hr,torusShift_add,add_neg_cancel,torusShift_zero]
  · intro i; change |-(r i)|≤(b:ℤ)+b; simpa using hb i

def markGraph (b:ℕ)(S:Finset (Site n)):SimpleGraph {x:Site n // x∈S} where
  Adj x y:=x≠y ∧ markJoin b S x.val y.val
  symm:=by intro x y h; exact ⟨Ne.symm h.1,mark_join_symmetric b S h.2⟩
  loopless:=by intro x h; exact h.1 rfl

theorem mark_reachable (b:ℕ)(S:Finset (Site n)){x y:Site n}
    (h:Relation.ReflTransGen (markJoin b S) x y)(hx:x∈S)(hy:y∈S):
    (markGraph b S).Reachable ⟨x,hx⟩ ⟨y,hy⟩:=by
  classical
  induction h with
  | refl=>exact SimpleGraph.Reachable.refl _
  | @tail u v _ hst ih=>
    have hu:=hst.1
    have hr:=ih hu
    by_cases huv:u=v
    · subst v; exact hr
    · have hG:(markGraph b S).Adj ⟨u,hu⟩ ⟨v,hy⟩:=by
        refine ⟨?_,hst⟩
        intro he
        exact huv (congrArg Subtype.val he)
      exact hr.trans hG.reachable

theorem mark_walk_lift (b:ℕ)(S:Finset (Site n))(x y:{x:Site n // x∈S})
    (p:(markGraph b S).Walk x y):
    ∃ r:Index,torusShift n x.val r=y.val ∧
      ∀ i,|r i|≤((b:ℤ)+b)*(p.length:ℤ):=by
  induction p with
  | nil=>exact ⟨0,torusShift_zero _ _,fun i=>by simp⟩
  | @cons u v w hab p ih=>
    obtain ⟨_,_,r,hr,hbr⟩:=hab.2
    obtain ⟨s,hs,hbs⟩:=ih
    refine ⟨r+s,?_,?_⟩
    · rw [←torusShift_add,hr,hs]
    · intro i
      change |r i+s i|≤((b:ℤ)+b)*((p.length+1:ℕ):ℤ)
      calc
        _ ≤ |r i|+|s i|:=abs_add_le _ _
        _ ≤ ((b:ℤ)+b)+((b:ℤ)+b)*(p.length:ℤ):=add_le_add (hbr i) (hbs i)
        _ = _:=by push_cast; ring

theorem actual_mark_radius (b:ℕ)(S:Finset (Site n))
    (hc:∀ x∈S,∀ y∈S,Relation.ReflTransGen (markJoin b S) x y)
    (x y:Site n)(hx:x∈S)(hy:y∈S):
    ∃ r:Index,torusShift n x r=y ∧ ∀ i,|r i|≤((b:ℤ)+b)*((S.card-1:ℕ):ℤ):=by
  classical
  obtain ⟨p,hp⟩:=(mark_reachable b S (hc x hx y hy) hx hy).exists_isPath
  obtain ⟨r,hr,hbr⟩:=mark_walk_lift b S _ _ p
  have hlen:=hp.length_lt
  have he:Fintype.card {x:Site n // x∈S}=S.card:=Fintype.card_coe _
  rw [he] at hlen
  have hL:p.length≤S.card-1:=by omega
  refine ⟨r,hr,?_⟩
  intro i
  exact (hbr i).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hL) (by positivity))

theorem actual_owner_radius (b:ℕ)(S:Finset (Site n))
    (hc:∀ x∈S,∀ y∈S,Relation.ReflTransGen (markJoin b S) x y)
    (x y:Site n)(hx:x∈S)(hy:y∈padded b S):
    ∃ r:Index,torusShift n x r=y ∧
      ∀ i,|r i|≤((b:ℤ)+b)*((S.card-1:ℕ):ℤ)+b:=by
  classical
  obtain ⟨z,hz,hyz⟩:=Finset.mem_biUnion.mp hy
  obtain ⟨r,hr,hbr⟩:=actual_mark_radius b S hc x z hx hz
  obtain ⟨s,hs,hbs⟩:=actual_lift_of_ball b z y hyz
  refine ⟨r+s,by rw [←torusShift_add,hr,hs],?_⟩
  intro i
  change |r i+s i|≤((b:ℤ)+b)*((S.card-1:ℕ):ℤ)+b
  exact (abs_add_le _ _).trans (add_le_add (hbr i) (hbs i))

end
end XuGap.ActualNativeRepairMarkRadius948

#print axioms XuGap.ActualNativeRepairMarkRadius948.mark_walk_lift
#print axioms XuGap.ActualNativeRepairMarkRadius948.actual_mark_radius
#print axioms XuGap.ActualNativeRepairMarkRadius948.actual_owner_radius
