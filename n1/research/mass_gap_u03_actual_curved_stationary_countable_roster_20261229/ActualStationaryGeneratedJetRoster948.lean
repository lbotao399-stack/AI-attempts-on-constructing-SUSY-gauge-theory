import XuGap.ActualStationaryGeneratedRosterAdd948

/-! Countable degree-zero/one/two roster algebra. Literal original
source-label sets are kept as disjoint unions/products. -/
noncomputable section
namespace XuGap.ActualStationaryGeneratedJetRoster948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryGeneratedRosterAdd948

structure Packet (X M:Type) where
  L0 : Type
  L1 : Type
  L2 : Type
  p0 : Family X M L0 0
  p1 : Family X M L1 1
  p2 : Family X M L2 2

variable {X M:Type}

def Packet.read [Fintype X] [DecidableEq X] (A:Packet X M) (u:M→ℂ) : Jet (R:=Matrix X X ℂ) :=
  ⟨A.p0.read u,A.p1.read u,A.p2.read u⟩

def Packet.ok (A:Packet X M) (u:M→ℂ):Prop :=
  A.p0.absRead u ∧ A.p1.absRead u ∧ A.p2.absRead u

def packetMul (A B:Packet X M) : Packet X M :=
  ⟨_,_,_,product A.p0 B.p0,
    addFamily (product A.p0 B.p1) (product A.p1 B.p0),
    addFamily (addFamily (product A.p0 B.p2) (product A.p1 B.p1)) (product A.p2 B.p0)⟩

theorem packet_mul_read [Fintype X] [DecidableEq X] (A B:Packet X M) (u:M→ℂ)
    (ha:A.ok u) (hb:B.ok u) :
    (packetMul A B).ok u ∧ (packetMul A B).read u=mul (A.read u) (B.read u) := by
  obtain ⟨a0,a1,a2⟩:=ha
  obtain ⟨b0,b1,b2⟩:=hb
  have h00:=product_read A.p0 B.p0 u a0 b0
  have h01:=product_read A.p0 B.p1 u a0 b1
  have h10:=product_read A.p1 B.p0 u a1 b0
  have h02:=product_read A.p0 B.p2 u a0 b2
  have h11:=product_read A.p1 B.p1 u a1 b1
  have h20:=product_read A.p2 B.p0 u a2 b0
  have h1:=add_read _ _ u h01.1 h10.1
  have h2a:=add_read _ _ u h02.1 h11.1
  have h2:=add_read _ _ u h2a.1 h20.1
  refine ⟨⟨h00.1,h1.1,h2.1⟩,?_⟩
  apply jet_ext <;> simp only [packetMul,Packet.read,mul]
  · exact h00.2
  · rw [h1.2,h01.2,h10.2]
  · rw [h2.2,h2a.2,h02.2,h11.2,h20.2]

def packetAdd (A B:Packet X M):Packet X M :=
  ⟨_,_,_,addFamily A.p0 B.p0,addFamily A.p1 B.p1,addFamily A.p2 B.p2⟩
def packetNeg (A:Packet X M):Packet X M :=
  ⟨_,_,_,negFamily A.p0,negFamily A.p1,negFamily A.p2⟩

theorem packet_add_read [Fintype X] [DecidableEq X] (A B:Packet X M) (u:M→ℂ)
    (ha:A.ok u) (hb:B.ok u) :
    (packetAdd A B).ok u ∧ (packetAdd A B).read u=add (A.read u) (B.read u) := by
  have h0:=add_read A.p0 B.p0 u ha.1 hb.1
  have h1:=add_read A.p1 B.p1 u ha.2.1 hb.2.1
  have h2:=add_read A.p2 B.p2 u ha.2.2 hb.2.2
  exact ⟨⟨h0.1,h1.1,h2.1⟩,jet_ext _ _ h0.2 h1.2 h2.2⟩

theorem packet_neg_read [Fintype X] [DecidableEq X] (A:Packet X M) (u:M→ℂ)
    (ha:A.ok u) :
    (packetNeg A).ok u ∧ (packetNeg A).read u=neg (A.read u) := by
  have h0:=neg_read A.p0 u ha.1
  have h1:=neg_read A.p1 u ha.2.1
  have h2:=neg_read A.p2 u ha.2.2
  exact ⟨⟨h0.1,h1.1,h2.1⟩,jet_ext _ _ h0.2 h1.2 h2.2⟩

end XuGap.ActualStationaryGeneratedJetRoster948
end
#print axioms XuGap.ActualStationaryGeneratedJetRoster948.packet_mul_read
#print axioms XuGap.ActualStationaryGeneratedJetRoster948.packet_add_read
#print axioms XuGap.ActualStationaryGeneratedJetRoster948.packet_neg_read
