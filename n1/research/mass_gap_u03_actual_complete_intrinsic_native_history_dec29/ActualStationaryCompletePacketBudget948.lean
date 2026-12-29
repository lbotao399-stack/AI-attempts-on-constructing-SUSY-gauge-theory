import XuGap.ActualStationaryGeneratedJetRoster948
import XuGap.ActualStationaryCompleteFamilyAdd948

/-! Actual ordered degree packet budget on canonical root rosters.
Every product keeps intermediate slots and marks; no fitted
generated-row constant is assumed once primitive budgets are given.
Larger left rate is the original finite connected-length reserve. -/
noncomputable section
namespace XuGap.ActualStationaryCompletePacketBudget948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCompleteFamilyAdd948

variable {X M:Type} [Fintype X]

def packetBudget (A:Packet X M) (d:X→X→ℝ) (ρ:X→M→ℝ) (a C0 C1 C2:ℝ):Prop :=
  budget A.p0 d ρ a C0 ∧ budget A.p1 d ρ a C1 ∧ budget A.p2 d ρ a C2

theorem neg_budget {L:Type*} {k:ℕ} (A:Family X M L k) (d:X→X→ℝ) (ρ:X→M→ℝ) (a C:ℝ)
    (h:budget A d ρ a C) : budget (negFamily A) d ρ a C := by
  have e : cost (negFamily A) d ρ a = cost A d ρ a := by
    funext x y l
    simp [cost,negFamily]
  unfold budget at *
  rwa [e]

theorem packet_neg_budget (A:Packet X M) (d:X→X→ℝ) (ρ:X→M→ℝ) (a C0 C1 C2:ℝ)
    (h:packetBudget A d ρ a C0 C1 C2):packetBudget (packetNeg A) d ρ a C0 C1 C2 :=
  ⟨neg_budget _ _ _ _ _ h.1,neg_budget _ _ _ _ _ h.2.1,neg_budget _ _ _ _ _ h.2.2⟩

theorem packet_add_budget (A B:Packet X M) (d:X→X→ℝ) (ρ:X→M→ℝ) (a A0 A1 A2 B0 B1 B2:ℝ)
    (ha:packetBudget A d ρ a A0 A1 A2) (hb:packetBudget B d ρ a B0 B1 B2):
    packetBudget (packetAdd A B) d ρ a (A0+B0) (A1+B1) (A2+B2) :=
  ⟨add_budget _ _ _ _ _ _ _ ha.1 hb.1,add_budget _ _ _ _ _ _ _ ha.2.1 hb.2.1,
    add_budget _ _ _ _ _ _ _ ha.2.2 hb.2.2⟩

set_option maxHeartbeats 400000 in
theorem packet_mul_budget (A B:Packet X M) (d:X→X→ℝ) (ρ:X→M→ℝ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m) (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z)
    (a A0 A1 A2 B0 B1 B2:ℝ) (ha:0≤a)
    (hA0:0≤A0) (hA1:0≤A1) (hA2:0≤A2) (hB0:0≤B0) (hB1:0≤B1) (hB2:0≤B2)
    (haP:packetBudget A d ρ (3*a) A0 A1 A2) (hbP:packetBudget B d ρ a B0 B1 B2):
    packetBudget (packetMul A B) d ρ a (3*A0*B0)
      (3*A0*B1+3*A1*B0) ((3*A0*B2+3*A1*B1)+3*A2*B0) := by
  obtain ⟨a0,a1,a2⟩:=haP
  obtain ⟨b0,b1,b2⟩:=hbP
  refine ⟨product_budget _ _ d ρ hd hρ0 hρ ht a A0 B0 ha hA0 hB0 (by decide) a0 b0,?_,?_⟩
  · exact add_budget _ _ d ρ a _ _
      (product_budget A.p0 B.p1 d ρ hd hρ0 hρ ht a A0 B1 ha hA0 hB1 (by decide) a0 b1)
      (product_budget A.p1 B.p0 d ρ hd hρ0 hρ ht a A1 B0 ha hA1 hB0 (by decide) a1 b0)
  · exact add_budget _ _ d ρ a _ _
      (add_budget _ _ d ρ a _ _
        (product_budget A.p0 B.p2 d ρ hd hρ0 hρ ht a A0 B2 ha hA0 hB2 (by decide) a0 b2)
        (product_budget A.p1 B.p1 d ρ hd hρ0 hρ ht a A1 B1 ha hA1 hB1 (by decide) a1 b1))
      (product_budget A.p2 B.p0 d ρ hd hρ0 hρ ht a A2 B0 ha hA2 hB0 (by decide) a2 b0)

end XuGap.ActualStationaryCompletePacketBudget948
end

#print axioms XuGap.ActualStationaryCompletePacketBudget948.packet_neg_budget
#print axioms XuGap.ActualStationaryCompletePacketBudget948.packet_add_budget
#print axioms XuGap.ActualStationaryCompletePacketBudget948.packet_mul_budget
