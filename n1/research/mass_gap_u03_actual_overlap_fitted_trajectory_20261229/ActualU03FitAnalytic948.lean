import XuGap.ActualU03HolomorphicFit948
import XuGap.ActualU03FitBounds948

/-! Actual holomorphic finite fitted family from original admissible
tail correction functions. Iterates compose the same actual reset
on each target, stay in smaller polydisc, converge uniformly. -/
noncomputable section
namespace XuGap.ActualU03FitAnalytic948
open Set Filter Topology Metric
open scoped BigOperators
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03CauchyLine948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03UniformFit948 XuGap.ActualU03HolomorphicFit948
variable {N:ℕ}

theorem iter_differentiable (P:OriginalFit N)
    (hΔ:∀ j<N,DifferentiableOn ℂ (fun b=>P.delta b j) (tailBox j P.c P.R)) :
    ∀ n,DifferentiableOn ℂ (iter P n) (targetDisk P) := by
  intro n
  induction n with
  | zero=>exact differentiableOn_const _
  | succ n ih=>
    apply differentiableOn_pi.mpr
    intro s
    change DifferentiableOn ℂ (fun z=>P.c s+z+∑ j∈Finset.range s.val,P.delta (iter P n z) j) (targetDisk P)
    apply DifferentiableOn.add ((differentiableOn_const (P.c s)).add differentiableOn_id)
    apply DifferentiableOn.sum
    intro j hj
    have hjn:j<N:=by have e:=Finset.mem_range.mp hj; omega
    apply (hΔ j hjn).comp ih
    intro δ hδ a _
    have h : ‖δ‖≤P.r 0/8 := (by simpa [targetDisk,mem_ball,dist_zero_right] using hδ : ‖δ‖<P.r 0/8).le
    have hb:=iter_box P δ h (actual_self P δ h) n a
    exact hb.trans_lt (by dsimp [OriginalFit.R] at *; linarith [P.pos a.val])

theorem actual_holomorphic (P:OriginalFit N)
    (hΔ:∀ j<N,DifferentiableOn ℂ (fun b=>P.delta b j) (tailBox j P.c P.R)) :
    DifferentiableOn ℂ (solved P) (targetDisk P) := by
  apply fitted_holomorphic P _ _ (iter_differentiable P hΔ)
  · intro δ hδ
    have h : ‖δ‖≤P.r 0/8 := (by simpa [targetDisk,mem_ball,dist_zero_right] using hδ : ‖δ‖<P.r 0/8).le
    exact actual_self P δ h
  · intro δ _
    exact actual_lip P δ

end XuGap.ActualU03FitAnalytic948
end
#print axioms XuGap.ActualU03FitAnalytic948.iter_differentiable
#print axioms XuGap.ActualU03FitAnalytic948.actual_holomorphic
