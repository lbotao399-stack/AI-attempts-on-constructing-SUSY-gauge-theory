import XuGap.ActualNativeRepairShortChart948

/-! Every actual ordered route within the complete short repair owner
has the same displacement as the chart endpoints. Repeated directed
edge labels are retained. A nonzero winding therefore forces the
original mark-count long-owner price. -/
namespace XuGap.ActualNativeRepairOwnerPathWinding948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairComponentRoutes948
open XuGap.ActualNativeRepairShortChart948
variable {n:ℕ}
noncomputable section

abbrev OwnerSite (b:ℕ)(S:Finset (Site n)) := {y:Site n // y∈padded b S}

inductive OwnerPath (b:ℕ)(S:Finset (Site n)):
    OwnerSite b S→OwnerSite b S→List Index→Prop where
  | nil (u:OwnerSite b S):OwnerPath b S u u []
  | cons {u v w:OwnerSite b S}{e:Index}{l:List Index}:
      torusShift n u.val e=v.val→(∀ i,|e i|≤1)→
      OwnerPath b S v w l→OwnerPath b S u w (e::l)

theorem actual_path_chart_sum (b:ℕ)(S:Finset (Site n))(x:Site n)
    (T:HeldOwnerChart b S x)(hshort:2*ownerBound b S+1<(n:ℤ))
    {u v:OwnerSite b S}{l:List Index}(p:OwnerPath b S u v l):
    T.lift u+l.sum=T.lift v:=by
  induction p with
  | nil u=>simp
  | @cons u v w e l he hb _ ih=>
    rw [List.sum_cons,←add_assoc,T.edge b S x hshort u v e he hb,ih]

theorem actual_closed_path_zero (b:ℕ)(S:Finset (Site n))(x:Site n)
    (T:HeldOwnerChart b S x)(hshort:2*ownerBound b S+1<(n:ℤ))
    (u:OwnerSite b S)(l:List Index)(p:OwnerPath b S u u l):l.sum=0:=by
  have h:=actual_path_chart_sum b S x T hshort p
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem actual_winding_mark_price (b:ℕ)(S:Finset (Site n))
    (hc:∀ x∈S,∀ y∈S,Relation.ReflTransGen (markJoin b S) x y)
    (x:Site n)(hx:x∈S)
    (u:OwnerSite b S)(l:List Index)(p:OwnerPath b S u u l)(hn:l.sum≠0):
    (n:ℤ)≤4*(b:ℤ)*(S.card:ℤ)+1:=by
  apply bad_chart_mark_price b S ⟨x,hx⟩
  intro hshort
  obtain ⟨T⟩:=actual_owner_chart b S hc x hx
  exact hn (actual_closed_path_zero b S x T hshort u l p)

end
end XuGap.ActualNativeRepairOwnerPathWinding948

#print axioms XuGap.ActualNativeRepairOwnerPathWinding948.actual_path_chart_sum
#print axioms XuGap.ActualNativeRepairOwnerPathWinding948.actual_closed_path_zero
#print axioms XuGap.ActualNativeRepairOwnerPathWinding948.actual_winding_mark_price
