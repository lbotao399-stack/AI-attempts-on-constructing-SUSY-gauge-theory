import WilsonPatch.SectorBudget
import WilsonPatch.SmoothLoss

/-!
# Both unconditioned magnetic columns avoid bounded total action
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



def smallMass (p : PatchChoice) (b : Micro S) (s : Set (Config b.side)) : Prop :=
  share b.vac s ≤ exp (-(b.side:ℝ)^4) ∧
  share (b.pair (3^p.j)) s ≤ exp (-(b.side:ℝ)^4)

theorem magnetic_tails (m : 0 < M) (a : fineTime p M b.side)
    (q : b.β ≤ B*(b.side:ℝ)^2) (t : 2 ≤ b.side) :
    0 < b.vac.integral ∧ 0 < (b.pair (3^p.j)).integral ∧
    ∀ s : Set (Config b.side), MeasurableSet s →
      (∀ A ∈ s, action A ≤ thresholdEnergy (commonCost p M B) b.side) → smallMass p b s := by
  have x := vacuum_budget (b:=b) (p:=p) m a q
  have y := pair_budget (b:=b) (p:=p) m a q
  exact ⟨x.positive,y.positive,fun _ r h => ⟨cold_event x t r h,cold_event y t r h⟩⟩

theorem onset (p : PatchChoice) (N : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∃ L : ℕ, ∀ i l : ℕ, L ≤ l →
      fineTime p M (32*3^i*3^l) ∧ N ≤ 32*3^i*3^l := by
  obtain ⟨M,m,L,a⟩ := common_depth p
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt N (by decide : 1<(3:ℕ))
  refine ⟨M,m,max k L,?_⟩
  intro i l t
  have x : 3^k ≤ (3:ℕ)^l := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨a i l (by omega),h.le.trans (x.trans (Nat.le_mul_of_pos_left _ (by positivity)))⟩

theorem two_columns (p : PatchChoice) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ i l : ℕ, L ≤ l →
    ∀ {S : MagneticScales} (b : Micro S), b.side = 32*3^i*3^l → b.β ≤ B*(b.side:ℝ)^2 →
      0 < b.vac.integral ∧ 0 < (b.pair (3^p.j)).integral ∧
      smallMass p b {A | action A ≤ c*(b.side:ℝ)^2} := by
  obtain ⟨M,m,L,g⟩ := onset p 2
  refine ⟨exp (-coldCost (commonCost p M B)),Real.exp_pos _,L,?_⟩
  intro i l r S b h q
  have a : fineTime p M b.side ∧ 2 ≤ b.side := h.symm ▸ g i l r
  obtain ⟨x,y,f⟩ := magnetic_tails (p:=p) m a.1 q a.2
  refine ⟨x,y,f _ (isClosed_le (action_cont _) continuous_const).measurableSet ?_⟩
  intro A t
  rw [cold_threshold]
  exact t

#print axioms XuGap.MagneticGrid.WilsonPatch.smallMass
#print axioms XuGap.MagneticGrid.WilsonPatch.magnetic_tails
#print axioms XuGap.MagneticGrid.WilsonPatch.onset
#print axioms XuGap.MagneticGrid.WilsonPatch.two_columns

end XuGap.MagneticGrid.WilsonPatch
