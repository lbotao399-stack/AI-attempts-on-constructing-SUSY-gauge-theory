import XuGap.ActualStationaryCompletePacketBudget948

/-! Spend a fixed connected-length reserve before the scale choice.
Reducing a positive rate never changes the actual canonical roster
or creates a new coefficient. -/
noncomputable section
namespace XuGap.ActualStationaryCompletePacketRate948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCompletePacketBudget948
open XuGap.ActualStationaryCompleteRadius948 XuGap.NativeStationaryInheritanceWeight947
variable {X M:Type} [Fintype X]

theorem budget_rate {L:Type*} {k:ℕ} (A:Family X M L k) (d:X→X→ℝ) (ρ:X→M→ℝ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m) (a b C:ℝ) (hab:a≤b) (h:budget A d ρ b C):
    budget A d ρ a C := by
  have hpos (x y:X) (l:L):0≤cost A d ρ a x y l :=
    mul_nonneg (rootedWeight_nonneg _ _ (completeRadius_nonneg d ρ hd hρ0 _ _ _)) (norm_nonneg _)
  have hle (x y:X) (l:L):cost A d ρ a x y l≤cost A d ρ b x y l := by
    have hr:=completeRadius_nonneg d ρ hd hρ0 x y (A.marks x y l)
    unfold cost rootedWeight
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hr)) (by linarith)) (norm_nonneg _)
  have hs (x y:X):Summable (cost A d ρ a x y):=
    Summable.of_nonneg_of_le (hpos x y) (hle x y) (h.1 x y)
  refine ⟨hs,?_,?_⟩
  · intro x
    exact (Finset.sum_le_sum (fun y _=>(hs x y).tsum_le_tsum (hle x y) (h.1 x y))).trans (h.2.1 x)
  · intro y
    exact (Finset.sum_le_sum (fun x _=>(hs x y).tsum_le_tsum (hle x y) (h.1 x y))).trans (h.2.2 y)

theorem packet_rate (A:Packet X M) (d:X→X→ℝ) (ρ:X→M→ℝ) (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (a b C0 C1 C2:ℝ) (hab:a≤b) (h:packetBudget A d ρ b C0 C1 C2):
    packetBudget A d ρ a C0 C1 C2 :=
  ⟨budget_rate _ _ _ hd hρ0 _ _ _ hab h.1,budget_rate _ _ _ hd hρ0 _ _ _ hab h.2.1,
   budget_rate _ _ _ hd hρ0 _ _ _ hab h.2.2⟩

end XuGap.ActualStationaryCompletePacketRate948
end

#print axioms XuGap.ActualStationaryCompletePacketRate948.budget_rate
#print axioms XuGap.ActualStationaryCompletePacketRate948.packet_rate
