import XuGap.ActualU03CauchyLine948
import XuGap.ActualU03TrajectoryResponse948

/-! Original all-level overlap scalar coupling fit from actual
holomorphic finer correction functions, exact source geometry and
(122.2) budgets, with no per-level independent target. -/
noncomputable section
namespace XuGap.ActualU03TrajectoryPacket948
open scoped BigOperators
open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03Ray948
open XuGap.ActualU03CauchyLine948 XuGap.ActualU03TrajectoryResponse948

variable {N:ℕ}

structure OriginalFit (N:ℕ) where
  x:ℂ
  m:ℕ→ℂ
  r:ℕ→ℝ
  d:ℕ→ℝ
  delta:Trial N→ℕ→ℂ
  pos:∀ s,0<r s
  mono:∀ i j:ℕ,i≤j → r i≤r j
  nonnegD:∀ j,0≤d j
  step : ∀ s:Fin (N+1),∑ j∈Finset.range s.val,d j≤(r s-r 0)/4
  sum : ∀ s:Fin (N+1),
    ∑ j∈Finset.range s.val, d j/r (j+1)≤1/400

  bound : ∀ j<N,∀ v∈tailBox j (fun s=>centers x m s.val) (fun s=>r s.val),‖delta v j‖≤d j
  hol : ∀ j<N,∀ b∈box (fun s=>centers x m s.val) (fun s=>r s.val),
    ∀ b'∈box (fun s=>centers x m s.val) (fun s=>r s.val),∀ t:ℝ,t∈Icc (0:ℝ) 1→b'≠b→
    DiffContOnCl ℂ (fun z=>delta (ray b b' z) j) (ball (t:ℂ) (r (j+1)/‖b'-b‖))

def OriginalFit.c (P:OriginalFit N):Trial N := fun s=>centers P.x P.m s.val
def OriginalFit.R (P:OriginalFit N):Fin (N+1)→ℝ := fun s=>P.r s.val

theorem actual_fit (P:OriginalFit N) (δ:ℂ) (hδ:‖δ‖≤P.r 0/8) :
    ∃! b,b∈box P.c P.R ∧ phi P.c δ P.delta b=b := by
  have hDelta:∀ b∈box P.c P.R,∀ j<N,‖P.delta b j‖≤P.d j := by
    intro b hb j hj
    apply P.bound j hj
    intro s _
    have h:=hb s
    exact h.trans_lt (by dsimp [OriginalFit.R] at *; linarith [P.pos s.val])
  have hLip:∀ b∈box P.c P.R,∀ b'∈box P.c P.R,∀ j<N,
      ‖P.delta b j-P.delta b' j‖≤(P.d j/P.r (j+1))*‖b-b'‖ := by
    intro b hb b' hb' j hj
    exact actual_cauchy_tail j P.c P.R b' b hb' hb (fun v=>P.delta v j) (P.d j) (P.r (j+1))
      (P.nonnegD j) (P.pos _) (fun s hs=>P.mono _ _ hs)
      (P.bound j hj) (P.hol j hj b' hb' b hb)
  exact fixed_fit P.c P.R δ P.delta (fun s=>(P.pos _).le)
    (phi_self P.c P.R δ P.delta P.d hδ (fun s=>P.mono 0 _ (Nat.zero_le _)) hDelta P.step)
    (phi_lip P.c P.R δ P.delta (fun j=>P.d j/P.r (j+1)) P.sum hLip)

end XuGap.ActualU03TrajectoryPacket948
end
#print axioms XuGap.ActualU03TrajectoryPacket948.actual_fit
