import XuGap.ActualStationaryVariableRoster948

/-! Actual variable-rate rooted rosters obey the original three
ordered plateau recovery instead of a fixed-rate synthetic history.
Both graph endpoints must recover before the scalar generated cost. -/
noncomputable section
namespace XuGap.ActualStationaryVariableRecovery948
open XuGap.ActualStationaryVariableRoster948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryPlateauRecovery948 XuGap.ActualStationaryThreeRecovery948

theorem actual_three_recovery (a1 a2 a3:ℕ→ℝ)
    (g1:∀ j,RootedRoster 1 (a1 j)) (g2:∀ j,RootedRoster 2 (a2 j))
    (s:∀ j,RootedRoster 2 (a3 j)) (B1 B2 B3:ℝ)
    (hB1:0<B1) (hB2:0<B2) (hB3:0<B3)
    (u1:∀ j,VariableUpdate (g1 j) (g1 (j+1)) (B1/4) (1/4))
    (u2:∀ j,(g1 j).mass≤B1→(g1 (j+1)).mass≤B1→
      VariableUpdate (g2 j) (g2 (j+1)) (B2/4) (1/4))
    (us:∀ j,(g1 j).mass≤B1→(g1 (j+1)).mass≤B1→
      (g2 j).mass≤B2→(g2 (j+1)).mass≤B2→
      VariableUpdate (s j) (s (j+1)) (B3/4) (1/4)):
    ∃ N,∀ j≥N,(g1 j).mass≤B1 ∧ (g2 j).mass≤B2 ∧ (s j).mass≤B3 := by
  apply triangular_recovery (fun j=>(g1 j).mass) (fun j=>(g2 j).mass) (fun j=>(s j).mass)
    B1 B2 B3 hB1 hB2 hB3
  · intro j
    linarith [(u1 j).mass_step]
  · intro j h0 h1
    linarith [(u2 j h0 h1).mass_step]
  · intro j h0 h1 h2 h3
    linarith [(us j h0 h1 h2 h3).mass_step]

end XuGap.ActualStationaryVariableRecovery948
end
#print axioms XuGap.ActualStationaryVariableRecovery948.actual_three_recovery
