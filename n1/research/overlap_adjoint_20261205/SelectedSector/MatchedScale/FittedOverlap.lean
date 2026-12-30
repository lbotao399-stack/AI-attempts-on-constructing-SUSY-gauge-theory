import SelectedSector.MeasuredSchedule

/-! Restrict the longer solution. The displacement from the stationary
prefix is accounted for by the same signed measurements as in
the displacement window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03RadiusBudget948 ActualU03SuperlogDelay948
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948
open ActualU03FitReality948 ActualU03CauchyLine948
open Metric
variable {P : Plateaus} {Cg Cf E x C κ : ℝ} {i N K : ℕ}
    (S : StationaryData P Cg Cf E)
    (A : Delayed x (11 * Real.log P.L₁ / (3 * Real.pi^2)) C K)

variable (hm : 2*κ+(2*Cg+2*Cf+8*E) < x/2)
    (D : ∀ i N, S.corrections x C i N)
open ActualU03UniformFit948 ActualU03TrajectoryResponse948
variable {l : ℕ} (hl : P.L₁ = 3^l)
    (hr : (3:ℝ)/Real.pi^2 * ((K:ℝ)*Real.log P.L₁) +
      (2*Cg+2*Cf+8*E) + 1 < ActualU03RadiusBudget948.radius x/100)

include hl in
theorem StationaryData.reindex (i N K : ℕ) (s : Fin (N+1)) :
    S.center x i (N+K) (sharedLevel K s) = S.center x (i+l*K) N s -
      ∑ j ∈ Finset.range K, (S.increment i (N+K) j : ℂ) := by
  simp only [center,centers,sharedLevel,Finset.sum_range_add,S.shared hl]
  abel

include hl hr in
theorem StationaryData.inside (i N : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ (S.packet A (D i (N+K))).r 0/8) :
    restrictFit N K (solved (S.packet A (D i (N+K))) z) ∈
      box (S.packet A (D (i+l*K) N)).c (S.packet A (D (i+l*K) N)).R := by
  let Q := S.packet A (D i (N+K))
  let B := S.packet A (D (i+l*K) N)
  obtain ⟨hb,he⟩ := solved_spec Q z hz
  intro s
  have hu := fit_slack Q hb hz (sharedLevel K s)
  rw [he] at hu
  have hc : Q.c (sharedLevel K s) = B.c s -
      ∑ j ∈ Finset.range K, (S.increment i (N+K) j : ℂ) :=
    S.reindex hl i N K s
  have h₀ : B.r 0 = ActualU03RadiusBudget948.radius x := by
    dsimp only [B,packet]
    simp
  have hm := B.mono 0 s.val (Nat.zero_le _)
  have hw : Q.r (K+s.val) ≤ 2*B.r s.val := A.widths s.val
  have hd : ‖Q.c (sharedLevel K s) - B.c s‖ ≤ B.r 0/2 := by
    rw [hc,sub_right_comm,sub_self,zero_sub,norm_neg,h₀]
    exact S.half hr i N
  change ‖solved Q z (sharedLevel K s) - B.c s‖ ≤ B.r s.val
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q.c (sharedLevel K s)) _).trans
    ((add_le_add hu hd).trans ?_)
  change Q.r 0/8 + (Q.r (K+s.val)-Q.r 0)/4 + B.r 0/2 ≤ B.r s.val
  linarith only [Q.pos 0,hw,hm]

#print axioms XuGap.SelectedSector.StationaryData.reindex
#print axioms XuGap.SelectedSector.StationaryData.inside
end XuGap.SelectedSector
