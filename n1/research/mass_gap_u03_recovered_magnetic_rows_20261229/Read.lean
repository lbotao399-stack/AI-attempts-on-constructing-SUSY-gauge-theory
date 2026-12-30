import Recovered.Chart
import XuGap.ActualStationaryCompleteGeneratedRead948

/-! The constant and the two measured coefficients come from the same countable packet. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryCompleteGraphBudget948
open XuGap.ActualStationaryCompleteBudgetRead948
variable {M L : Type}
open XuGap.ActualStationaryCompleteGeneratedRead948
variable {E : Chart n M}

def jetCap {d : Slot n → Slot n → ℝ} {ρ : Slot n → M → ℝ} (F : Cert d ρ a) := F.c0 + F.c1 + F.c2

def jetRead (E : Chart n M) (F : Cert E.d E.ρ a) (A : Config n) := F.p.read (sample A E.mark)

theorem packet_ok (F : Cert E.d E.ρ a) (A : Config n) (ha : 0 ≤ a) :
    F.p.ok (sample A E.mark) :=
  Cert.ok_of_bound F _ 1 E.hd E.hp ha zero_le_one (fun m => loop_absolute A (E.mark m))

theorem packet_price (F : Cert E.d E.ρ a)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (ha : 0 ≤ a) (h : window n 1 a) :
    priced (measured s n) (jetRead E F A) (jetCap F) := by
  have u := family_edges q E.hd E.hp ha (intrinsic _ E.hd E.length) h F.bound.2.1
  have v := family_edges q E.hd E.hp ha (intrinsic _ E.hd E.length)
    (second_window ha h) F.bound.2.2
  exact ⟨_,_,_,F.h0,F.h1,F.h2,le_rfl,
    unmarked E A ha F.bound.1,u.2,v.2⟩

theorem transport_price (F : Cert E.d E.ρ a)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (ha : 0 ≤ a) (h : window n 2 a) :
    edges (jetRead E F A).c2 (F.c2 * measured s n) :=
  (family_edges q E.hd E.hp ha (intrinsic _ E.hd E.length) h F.bound.2.2).2

#print axioms XuGap.MagneticGrid.Recovered.jetCap
#print axioms XuGap.MagneticGrid.Recovered.jetRead
#print axioms XuGap.MagneticGrid.Recovered.packet_ok
#print axioms XuGap.MagneticGrid.Recovered.packet_price
#print axioms XuGap.MagneticGrid.Recovered.transport_price

end XuGap.MagneticGrid.Recovered
end
