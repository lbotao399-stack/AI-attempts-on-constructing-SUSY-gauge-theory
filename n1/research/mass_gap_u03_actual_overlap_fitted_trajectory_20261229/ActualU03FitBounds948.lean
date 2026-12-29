import XuGap.ActualU03TrajectoryPacket948

/-! Same source packet supplies self-map and contraction used in
the uniform holomorphic fit; no independent Lipschitz assumption. -/
noncomputable section
namespace XuGap.ActualU03FitBounds948
open scoped BigOperators
open Set
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03CauchyLine948
open XuGap.ActualU03TrajectoryPacket948

variable {N:ℕ}

theorem actual_self (P:OriginalFit N) (δ:ℂ) (hδ:‖δ‖≤P.r 0/8) :
    MapsTo (phi P.c δ P.delta) (box P.c P.R) (box P.c P.R) := by
  apply phi_self P.c P.R δ P.delta P.d hδ (fun s=>P.mono 0 _ (Nat.zero_le _)) _ P.step
  intro b hb j hj
  apply P.bound j hj
  intro s _
  have h:=hb s
  exact h.trans_lt (by dsimp [OriginalFit.R] at *; linarith [P.pos s.val])

theorem actual_lip (P:OriginalFit N) (δ:ℂ) :
    ∀ b∈box P.c P.R,∀ b'∈box P.c P.R,
      ‖phi P.c δ P.delta b-phi P.c δ P.delta b'‖≤(1/400:ℝ)*‖b-b'‖ := by
  apply phi_lip P.c P.R δ P.delta (fun j=>P.d j/P.r (j+1)) P.sum
  intro b hb b' hb' j hj
  exact actual_cauchy_tail j P.c P.R b' b hb' hb (fun v=>P.delta v j) (P.d j) (P.r (j+1))
    (P.nonnegD j) (P.pos _) (fun s hs=>P.mono _ _ hs)
    (P.bound j hj) (P.hol j hj b' hb' b hb)

end XuGap.ActualU03FitBounds948
end
#print axioms XuGap.ActualU03FitBounds948.actual_self
#print axioms XuGap.ActualU03FitBounds948.actual_lip
