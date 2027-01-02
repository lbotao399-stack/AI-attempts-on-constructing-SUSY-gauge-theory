import OrderedLinks.Word

/-! The norm estimate for a noncommuting product uses the sum of its velocities. The logarithm is evaluated only at the identity for this estimate. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau tau_nn tau_one linkCost)
open HeldChart (link logarithm left speed)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m N P : ℕ} [NeZero m] {t D W : ℝ}
    {x : Site m} {o : ActualNativeFaceSelectorBall851.Site m} {e : Link m}
    {L : List (Link m → E →L[ℝ] (Fin 3 → ℝ))} {V : Config m}

open FrozenLog (up up_le)

def motionCost (N j : ℕ) : ℝ := j * (up*linkCost N)

theorem motion_nn (N j : ℕ) : 0 ≤ motionCost N j :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (zero_le_one.trans up_le)
    (by linarith [LocalRows.link_large N]))

omit [NeZero m] in
theorem motion (N : ℕ) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (h : ∀ A ∈ L, ‖A e‖ ≤ D) :
    angular N 0 t (motionCost N L.length * D) (fun y => word L t y e) := by
  induction L with
  | nil =>
    rw [show motionCost N (List.length (α := Link m → E →L[ℝ] (Fin 3 → ℝ)) []) * D = 0 by simp [motionCost]]
    exact FrozenLog.stationary N _ 1 ht
  | cons A R ih =>
    have w := (LocalRows.single (b := e) (L := A) N (fun _ => 1) ht lt hd
      (h A List.mem_cons_self)).motion
    simp only [left,mul_one] at w
    have b := FrozenLog.to_angular (U := fun y => link (t • A e y)) w
    have hn := zero_le_one.trans up_le
    have hl : 0 ≤ linkCost N := by linarith [LocalRows.link_large N]
    have v := FrozenLog.product b (ih (fun B hb => h B (List.mem_cons_of_mem _ hb))) lt
      (by positivity) (mul_nonneg (motion_nn _ _) hd)
    rw [show motionCost N (A::R).length * D =
      up*(linkCost N*D)+motionCost N R.length * D by
        simp only [motionCost,List.length_cons,Nat.cast_add,Nat.cast_one]; ring]
    exact v

theorem log_bound (N : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ i ≤ N, ‖iteratedFDeriv ℝ i logarithm 1‖ ≤ C := by
  obtain ⟨C,h,b⟩ := HeldChart.finite_bounds (isCompact_singleton (x := (1:Mat2)))
    HeldChart.smooth_log N
  exact ⟨C,h,b 1 (Set.mem_singleton _)⟩

def logCost (N j : ℕ) : ℝ :=
  (2+(N.factorial:ℝ)*(log_bound N).choose)*(2*motionCost N j)

theorem log_nn (N j : ℕ) : 0 ≤ logCost N j := by
  have hc := zero_le_one.trans (log_bound N).choose_spec.1
  have hm := motion_nn N j
  unfold logCost
  positivity

omit [NeZero m] in
theorem velocity (N : ℕ) (ht : 0 < t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (h : ∀ A ∈ L, ‖A e‖ ≤ D) :
    speed N 0 1 (logCost N L.length * D)
      (fun y => t⁻¹ • logarithm (fundamental (word L t y e))) := by
  have v := FrozenLog.from_angular (motion N ht.le lt hd h)
  have hm := motion_nn N L.length
  have b : ContDiff ℝ N logarithm := HeldChart.smooth_log.of_le
    (WithTop.coe_le_coe.mpr (show (N:ℕ∞) ≤ ⊤ from le_top))
  have a := v.post ht.le lt (by positivity) b (zero_le_one.trans (log_bound N).choose_spec.1)
    (by rw [start]; exact (log_bound N).choose_spec.2)
  rw [logCost,mul_assoc,mul_assoc]
  exact FrozenLog.unscale ht a

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.motionCost
#print axioms XuGap.OrderedLinks.motion_nn
#print axioms XuGap.OrderedLinks.motion
#print axioms XuGap.OrderedLinks.log_bound
#print axioms XuGap.OrderedLinks.logCost
#print axioms XuGap.OrderedLinks.log_nn
#print axioms XuGap.OrderedLinks.velocity
