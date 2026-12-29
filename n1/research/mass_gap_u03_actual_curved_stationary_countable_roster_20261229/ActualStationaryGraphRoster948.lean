import XuGap.ActualStationaryGeneratedJetRoster948

/-! Original Curved graph formula assembled from countable primitive
packets, exactly including the lower field subtraction and occupied/
complementary slots. -/
noncomputable section
namespace XuGap.ActualStationaryGraphRoster948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryGeneratedJetRoster948

variable {X M:Type}

def packetTriple (A B C:Packet X M) : Packet X M := packetMul (packetMul A B) C
def packetSub (A B:Packet X M) : Packet X M := packetAdd A (packetNeg B)

theorem packet_triple_read [Fintype X] [DecidableEq X] (A B C:Packet X M) (u:M→ℂ)
    (ha:A.ok u) (hb:B.ok u) (hc:C.ok u) :
    (packetTriple A B C).ok u ∧ (packetTriple A B C).read u=triple (A.read u) (B.read u) (C.read u) := by
  have h:=packet_mul_read A B u ha hb
  have hh:=packet_mul_read (packetMul A B) C u h.1 hc
  exact ⟨hh.1,by rw [packetTriple,hh.2,h.2,triple]⟩

theorem packet_sub_read [Fintype X] [DecidableEq X] (A B:Packet X M) (u:M→ℂ)
    (ha:A.ok u) (hb:B.ok u) :
    (packetSub A B).ok u ∧ (packetSub A B).read u=sub (A.read u) (B.read u) := by
  have h:=packet_neg_read B u hb
  have hh:=packet_add_read A (packetNeg B) u ha h.1
  exact ⟨hh.1,by rw [packetSub,hh.2,h.2]; apply jet_ext <;> simp [add,neg,sub,sub_eq_add_neg]⟩

def graphRoster (U H Dd Q D G:Packet X M) : Packet X M :=
  packetTriple (packetSub U H) (packetSub (packetNeg (packetTriple Dd Q D)) G) H

theorem graph_roster_read [Fintype X] [DecidableEq X] (U H Dd Q D G:Packet X M) (u:M→ℂ)
    (hU:U.ok u) (hH:H.ok u) (hDd:Dd.ok u) (hQ:Q.ok u) (hD:D.ok u) (hG:G.ok u)
    (hOne:U.read u=one) :
    (graphRoster U H Dd Q D G).ok u ∧
      (graphRoster U H Dd Q D G).read u=unmatched (H.read u) (Dd.read u) (Q.read u) (D.read u) (G.read u) := by
  have h0:=packet_sub_read U H u hU hH
  have h1:=packet_triple_read Dd Q D u hDd hQ hD
  have h2:=packet_neg_read (packetTriple Dd Q D) u h1.1
  have h3:=packet_sub_read (packetNeg (packetTriple Dd Q D)) G u h2.1 hG
  have h4:=packet_triple_read (packetSub U H) (packetSub (packetNeg (packetTriple Dd Q D)) G) H u h0.1 h3.1 hH
  exact ⟨h4.1,by rw [graphRoster,h4.2,h0.2,hOne,h3.2,h2.2,h1.2,unmatched_sandwich]⟩

end XuGap.ActualStationaryGraphRoster948
end
#print axioms XuGap.ActualStationaryGraphRoster948.graph_roster_read
