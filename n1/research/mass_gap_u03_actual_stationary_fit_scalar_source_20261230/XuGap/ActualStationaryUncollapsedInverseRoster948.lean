import XuGap.ActualStationaryInverseRoster948

/-! Actual stationary inverse derivatives retain the full original
degree-zero Neumann/path label roster. A collapsed matrix constant
is insufficient for complete query support in Components.
The degree-zero read is the SAME true Gram inverse; all lower and
ordered products use its labels, not a synthetic single term. -/
noncomputable section
namespace XuGap.ActualStationaryUncollapsedInverseRoster948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryGeneratedJetRoster948 XuGap.ActualStationaryGraphRoster948
variable {X M L:Type}

def inverseOneActual (Z:Packet X M) (q:Family X M L 0):=
  negFamily (product (product q Z.p1) q)

def inverseTwoActual (Z:Packet X M) (q:Family X M L 0):=
  addFamily (k:=2) (product (k:=2) (l:=0) (product (k:=1) (l:=1) (product (product q Z.p1) q) Z.p1) q)
    (negFamily (product (k:=2) (l:=0) (product (k:=0) (l:=2) q Z.p2) q))

def inverseActualRoster (Z:Packet X M) (q:Family X M L 0):Packet X M:=
  ⟨_,_,_,q,inverseOneActual Z q,inverseTwoActual Z q⟩

theorem inverse_one_actual_read [Fintype X] (Z:Packet X M) (q:Family X M L 0) (u:M→ℂ)
    (hq:q.absRead u) (hZ:Z.p1.absRead u):
    (inverseOneActual Z q).absRead u ∧ (inverseOneActual Z q).read u=
      -(q.read u*Z.p1.read u*q.read u):=by
  have h1:=product_read q Z.p1 u hq hZ
  have h2:=product_read (product q Z.p1) q u h1.1 hq
  have h3:=neg_read (product (product q Z.p1) q) u h2.1
  exact ⟨h3.1,by rw [inverseOneActual,h3.2,h2.2,h1.2]⟩

theorem inverse_two_actual_read [Fintype X] (Z:Packet X M) (q:Family X M L 0) (u:M→ℂ)
    (hq:q.absRead u) (hZ1:Z.p1.absRead u) (hZ2:Z.p2.absRead u):
    (inverseTwoActual Z q).absRead u ∧ (inverseTwoActual Z q).read u=
      q.read u*Z.p1.read u*q.read u*Z.p1.read u*q.read u-q.read u*Z.p2.read u*q.read u:=by
  let qz:=product q Z.p1
  have hqz:=product_read q Z.p1 u hq hZ1
  let qzq:=product qz q
  have hqzq:=product_read qz q u hqz.1 hq
  let a:=product (product qzq Z.p1) q
  let b:=product (product q Z.p2) q
  have ha0:=product_read qzq Z.p1 u hqzq.1 hZ1
  have ha:=product_read (product qzq Z.p1) q u ha0.1 hq
  have hb0:=product_read q Z.p2 u hq hZ2
  have hb:=product_read (product q Z.p2) q u hb0.1 hq
  have hbn:=neg_read b u hb.1
  have h:=add_read a (negFamily b) u ha.1 hbn.1
  have hRa:a.read u=q.read u*Z.p1.read u*q.read u*Z.p1.read u*q.read u:=by
    change (product (product qzq Z.p1) q).read u=_
    rw [ha.2,ha0.2,hqzq.2,hqz.2]
  have hRb:b.read u=q.read u*Z.p2.read u*q.read u:=by
    change (product (product q Z.p2) q).read u=_
    rw [hb.2,hb0.2]
  refine ⟨h.1,?_⟩
  change (addFamily a (negFamily b)).read u=_
  rw [h.2,hbn.2,hRa,hRb,sub_eq_add_neg]

theorem inverse_actual_roster_read [Fintype X] [DecidableEq X] (Z:Packet X M) (q:Family X M L 0)
    (u:M→ℂ) (hZ:Z.ok u) (hq:q.absRead u) (P:Jet (R:=Matrix X X ℂ))
    (hP:mul (Z.read u) P=one) (hQ:q.read u=P.c0) (hleft:P.c0*(Z.read u).c0=1):
    (inverseActualRoster Z q).ok u ∧ (inverseActualRoster Z q).read u=P:=by
  have h1:=inverse_one_actual_read Z q u hq hZ.2.1
  have h2:=inverse_two_actual_read Z q u hq hZ.2.1 hZ.2.2
  refine ⟨⟨hq,h1.1,h2.1⟩,?_⟩
  apply jet_ext
  · exact hQ
  · exact h1.2.trans (by rw [hQ,inv1 (Z.read u) P hP hleft];rfl)
  · exact h2.2.trans (by rw [hQ,inv2 (Z.read u) P hP hleft];rfl)

theorem actual_uncollapsed_graph_read [Fintype X] [DecidableEq X]
    (U H Dd D G Z:Packet X M) (q:Family X M L 0) (u:M→ℂ)
    (hU:U.ok u) (hH:H.ok u) (hDd:Dd.ok u) (hD:D.ok u) (hG:G.ok u)
    (hZ:Z.ok u) (hq:q.absRead u) (hOne:U.read u=one)
    (Q:Jet (R:=Matrix X X ℂ))
    (hP:mul (Z.read u) Q=one) (hQ:q.read u=Q.c0) (hleft:Q.c0*(Z.read u).c0=1):
    (graphRoster U H Dd (inverseActualRoster Z q) D G).ok u ∧
    (graphRoster U H Dd (inverseActualRoster Z q) D G).read u=
      unmatched (H.read u) (Dd.read u) Q (D.read u) (G.read u):=by
  have hq0:=inverse_actual_roster_read Z q u hZ hq Q hP hQ hleft
  obtain ⟨hk,he⟩:=graph_roster_read U H Dd (inverseActualRoster Z q) D G u hU hH hDd hq0.1 hD hG hOne
  exact ⟨hk,by rw [he,hq0.2]⟩

end XuGap.ActualStationaryUncollapsedInverseRoster948
end
#print axioms XuGap.ActualStationaryUncollapsedInverseRoster948.inverse_one_actual_read
#print axioms XuGap.ActualStationaryUncollapsedInverseRoster948.inverse_two_actual_read
#print axioms XuGap.ActualStationaryUncollapsedInverseRoster948.inverse_actual_roster_read
#print axioms XuGap.ActualStationaryUncollapsedInverseRoster948.actual_uncollapsed_graph_read
