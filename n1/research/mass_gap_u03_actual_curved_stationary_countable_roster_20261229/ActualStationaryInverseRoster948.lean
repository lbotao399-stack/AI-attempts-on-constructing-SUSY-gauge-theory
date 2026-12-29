import XuGap.ActualStationaryGraphRoster948

/-! Literal inverse jets from the same true zeroth inverse, not another
chosen countable source. Degree-one/two terms are exact noncommuting
convolutions of original Gram roster and actual Q0. -/
noncomputable section
namespace XuGap.ActualStationaryInverseRoster948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryGeneratedJetRoster948

variable {X M:Type}

def constant (Q:Matrix X X ℂ) : Family X M Unit 0 :=
  ⟨fun x y _=>Q x y,fun _ _ _=>[],fun _ _ _=>rfl⟩

theorem constant_read (Q:Matrix X X ℂ) (u:M→ℂ) :
    (constant Q).absRead u ∧ (constant Q).read u=Q := by
  constructor
  · intro x y
    exact hasSum_fintype _ |>.summable
  · ext x y
    simp [Family.read,constant,XuGap.ActualStationaryCountableMarkedEval948.eval,tsum_fintype]

def inverseOne (Z:Packet X M) (Q:Matrix X X ℂ) :=
  negFamily (product (product (constant (M:=M) Q) Z.p1) (constant (M:=M) Q))

def inverseTwo (Z:Packet X M) (Q:Matrix X X ℂ) :=
  let q := constant (M:=M) Q
  addFamily (k:=2) (product (k:=2) (l:=0) (product (k:=1) (l:=1) (product (product q Z.p1) q) Z.p1) q)
    (negFamily (product (k:=2) (l:=0) (product (k:=0) (l:=2) q Z.p2) q))

def inverseRoster (Z:Packet X M) (Q:Matrix X X ℂ):Packet X M :=
  ⟨_,_,_,constant (M:=M) Q,inverseOne Z Q,inverseTwo Z Q⟩

theorem inverse_one_read [Fintype X] (Z:Packet X M) (Q:Matrix X X ℂ) (u:M→ℂ)
    (hZ:Z.p1.absRead u) :
    (inverseOne Z Q).absRead u ∧ (inverseOne Z Q).read u= -(Q*Z.p1.read u*Q) := by
  let q := constant (M:=M) Q
  have hq:=constant_read Q u (M:=M)
  have h1:=product_read q Z.p1 u hq.1 hZ
  have h2:=product_read (product q Z.p1) q u h1.1 hq.1
  have h3:=neg_read (product (product q Z.p1) q) u h2.1
  refine ⟨h3.1,?_⟩
  rw [inverseOne,show constant (M:=M) Q=q from rfl,h3.2,h2.2,h1.2,hq.2]

set_option maxHeartbeats 800000 in
theorem inverse_two_read [Fintype X] (Z:Packet X M) (Q:Matrix X X ℂ) (u:M→ℂ)
    (hZ1:Z.p1.absRead u) (hZ2:Z.p2.absRead u) :
    (inverseTwo Z Q).absRead u ∧ (inverseTwo Z Q).read u=
      Q*Z.p1.read u*Q*Z.p1.read u*Q-Q*Z.p2.read u*Q := by
  let q:=constant (M:=M) Q
  have hq:=constant_read Q u (M:=M)
  let qz:=product q Z.p1
  have hqz:=product_read q Z.p1 u hq.1 hZ1
  let qzq:=product qz q
  have hqzq:=product_read qz q u hqz.1 hq.1
  let a:=product (product qzq Z.p1) q
  let b:=product (product q Z.p2) q
  have ha0:=product_read qzq Z.p1 u hqzq.1 hZ1
  have ha:=product_read (product qzq Z.p1) q u ha0.1 hq.1
  have hb0:=product_read q Z.p2 u hq.1 hZ2
  have hb:=product_read (product q Z.p2) q u hb0.1 hq.1
  have hbn:=neg_read b u hb.1
  have h:=add_read a (negFamily b) u ha.1 hbn.1
  have hRa : a.read u=Q*Z.p1.read u*Q*Z.p1.read u*Q := by
    change (product (product qzq Z.p1) q).read u = _
    rw [ha.2,ha0.2,hqzq.2,hqz.2,hq.2]
  have hRb : b.read u=Q*Z.p2.read u*Q := by
    change (product (product q Z.p2) q).read u = _
    rw [hb.2,hb0.2,hq.2]
  refine ⟨h.1,?_⟩
  -- Name the finite dependent roster before rewriting it.
  change (addFamily a (negFamily b)).read u=_
  rw [h.2,hbn.2,hRa,hRb,sub_eq_add_neg]

theorem inverse_roster_read [Fintype X] [DecidableEq X] (Z:Packet X M) (Q:Matrix X X ℂ) (u:M→ℂ)
    (hZ:Z.ok u) (P:Jet (R:=Matrix X X ℂ))
    (hP:mul (Z.read u) P=one) (hQ:Q=P.c0) (hleft:P.c0*(Z.read u).c0=1) :
    (inverseRoster Z Q).ok u ∧ (inverseRoster Z Q).read u=P := by
  have h0:=constant_read Q u (M:=M)
  have h1:=inverse_one_read Z Q u hZ.2.1
  have h2:=inverse_two_read Z Q u hZ.2.1 hZ.2.2
  refine ⟨⟨h0.1,h1.1,h2.1⟩,?_⟩
  apply jet_ext
  · exact h0.2.trans hQ
  · exact h1.2.trans (by rw [hQ,inv1 (Z.read u) P hP hleft]; rfl)
  · exact h2.2.trans (by rw [hQ,inv2 (Z.read u) P hP hleft]; rfl)

end XuGap.ActualStationaryInverseRoster948
end
#print axioms XuGap.ActualStationaryInverseRoster948.inverse_roster_read

#print axioms XuGap.ActualStationaryInverseRoster948.inverse_one_read
#print axioms XuGap.ActualStationaryInverseRoster948.inverse_two_read
