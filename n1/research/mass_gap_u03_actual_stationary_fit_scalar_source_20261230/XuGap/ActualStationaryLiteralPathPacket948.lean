import XuGap.ActualStationaryLiteralPathFamily948
import XuGap.ActualStationaryGraphRoster948

/-! Full original path packets through degree two. Unlike the
earlier marked-radius receiver, the unmarked reads and full
lengths survive literal sums, products and lower subtraction.
Same-rate costs convolve in the Taylor degree. -/
noncomputable section
namespace XuGap.ActualStationaryLiteralPathPacket948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryGeneratedJetRoster948 XuGap.ActualStationaryGraphRoster948
open XuGap.ActualStationaryLiteralPathFamily948
variable {X M S L R:Type} [Fintype X] [DecidableEq S]

omit [DecidableEq S] in
theorem plus_budget {k:ℕ} (A:LiteralPath X M L S k) (B:LiteralPath X M R S k)
    (a C D:ℝ) (ha:bound A a C) (hb:bound B a D):bound (plus A B) a (C+D):=by
  have hs(x y:X):Summable (cost (plus A B) a x y):=by
    let g:=cost (plus A B) a x y
    have hl:Summable (g∘Sum.inl):=ha.1 x y
    have hr:Summable (g∘Sum.inr):=hb.1 x y
    exact Summable.sum g hl hr
  have he(x y:X):(∑' t,cost (plus A B) a x y t)=
      (∑' l,cost A a x y l)+(∑' r,cost B a x y r):=by
    let g:=cost (plus A B) a x y
    have hl:Summable (g∘Sum.inl):=ha.1 x y
    have hr:Summable (g∘Sum.inr):=hb.1 x y
    exact Summable.tsum_sum hl hr
  refine ⟨hs,?_,?_⟩
  · intro x
    simp_rw [he,Finset.sum_add_distrib]
    exact add_le_add (ha.2.1 x) (hb.2.1 x)
  · intro y
    simp_rw [he,Finset.sum_add_distrib]
    exact add_le_add (ha.2.2 y) (hb.2.2 y)

omit [DecidableEq S] in
theorem minus_budget {k:ℕ}(A:LiteralPath X M L S k) (a C:ℝ)
    (h:bound A a C):bound (minus A) a C:=by
  have e:cost (minus A) a=cost A a:=by
    funext x y l
    simp [cost,minus,negFamily]
  unfold bound at *
  rwa [e]

structure FullPacket (X M S:Type) where
  L0:Type
  L1:Type
  L2:Type
  p0:LiteralPath X M L0 S 0
  p1:LiteralPath X M L1 S 1
  p2:LiteralPath X M L2 S 2

def FullPacket.base (A:FullPacket X M S):Packet X M:=
  ⟨_,_,_,A.p0.source,A.p1.source,A.p2.source⟩

def FullPacket.budget (A:FullPacket X M S) (a C0 C1 C2:ℝ):Prop:=
  bound A.p0 a C0 ∧ bound A.p1 a C1 ∧ bound A.p2 a C2

def fullMul (A B:FullPacket X M S):FullPacket X M S:=
  ⟨_,_,_,concat A.p0 B.p0,
    plus (concat A.p0 B.p1) (concat A.p1 B.p0),
    plus (plus (concat A.p0 B.p2) (concat A.p1 B.p1)) (concat A.p2 B.p0)⟩

def fullAdd (A B:FullPacket X M S):FullPacket X M S:=
  ⟨_,_,_,plus A.p0 B.p0,plus A.p1 B.p1,plus A.p2 B.p2⟩

def fullNeg (A:FullPacket X M S):FullPacket X M S:=
  ⟨_,_,_,minus A.p0,minus A.p1,minus A.p2⟩

omit [Fintype X] in
theorem mul_base (A B:FullPacket X M S):
    (fullMul A B).base=packetMul A.base B.base:=rfl

omit [Fintype X] [DecidableEq S] in
theorem add_base (A B:FullPacket X M S):
    (fullAdd A B).base=packetAdd A.base B.base:=rfl

omit [Fintype X] [DecidableEq S] in
theorem neg_base (A:FullPacket X M S):
    (fullNeg A).base=packetNeg A.base:=rfl

theorem mul_budget (A B:FullPacket X M S) (a A0 A1 A2 B0 B1 B2:ℝ)
    (ha0:0≤A0) (ha1:0≤A1) (ha2:0≤A2) (hb0:0≤B0) (hb1:0≤B1) (hb2:0≤B2)
    (hA:A.budget a A0 A1 A2) (hB:B.budget a B0 B1 B2):
    (fullMul A B).budget a (A0*B0) (A0*B1+A1*B0) ((A0*B2+A1*B1)+A2*B0):=by
  obtain ⟨a0,a1,a2⟩:=hA
  obtain ⟨b0,b1,b2⟩:=hB
  exact ⟨concat_budget _ _ _ _ _ ha0 hb0 a0 b0,
    plus_budget _ _ _ _ _ (concat_budget _ _ _ _ _ ha0 hb1 a0 b1) (concat_budget _ _ _ _ _ ha1 hb0 a1 b0),
    plus_budget _ _ _ _ _
      (plus_budget _ _ _ _ _ (concat_budget _ _ _ _ _ ha0 hb2 a0 b2) (concat_budget _ _ _ _ _ ha1 hb1 a1 b1))
      (concat_budget _ _ _ _ _ ha2 hb0 a2 b0)⟩

omit [DecidableEq S] in
theorem add_budget (A B:FullPacket X M S) (a A0 A1 A2 B0 B1 B2:ℝ)
    (hA:A.budget a A0 A1 A2) (hB:B.budget a B0 B1 B2):
    (fullAdd A B).budget a (A0+B0) (A1+B1) (A2+B2):=
  ⟨plus_budget _ _ _ _ _ hA.1 hB.1,plus_budget _ _ _ _ _ hA.2.1 hB.2.1,plus_budget _ _ _ _ _ hA.2.2 hB.2.2⟩

omit [DecidableEq S] in
theorem neg_budget (A:FullPacket X M S) (a A0 A1 A2:ℝ) (hA:A.budget a A0 A1 A2):
    (fullNeg A).budget a A0 A1 A2:=
  ⟨minus_budget _ _ _ hA.1,minus_budget _ _ _ hA.2.1,minus_budget _ _ _ hA.2.2⟩

def fullTriple (A B C:FullPacket X M S):FullPacket X M S:=fullMul (fullMul A B) C
def fullSub (A B:FullPacket X M S):FullPacket X M S:=fullAdd A (fullNeg B)
def fullGraph (U H Dd Q D G:FullPacket X M S):FullPacket X M S:=
  fullTriple (fullSub U H) (fullSub (fullNeg (fullTriple Dd Q D)) G) H

omit [Fintype X] in
theorem full_graph_base (U H Dd Q D G:FullPacket X M S):
    (fullGraph U H Dd Q D G).base=graphRoster U.base H.base Dd.base Q.base D.base G.base:=rfl

end XuGap.ActualStationaryLiteralPathPacket948
end
#print axioms XuGap.ActualStationaryLiteralPathPacket948.plus_budget
#print axioms XuGap.ActualStationaryLiteralPathPacket948.minus_budget
#print axioms XuGap.ActualStationaryLiteralPathPacket948.mul_budget
#print axioms XuGap.ActualStationaryLiteralPathPacket948.add_budget
#print axioms XuGap.ActualStationaryLiteralPathPacket948.neg_budget
#print axioms XuGap.ActualStationaryLiteralPathPacket948.full_graph_base
