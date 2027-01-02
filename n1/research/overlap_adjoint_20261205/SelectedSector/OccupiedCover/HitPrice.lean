import OccupiedCover.Exponential

/-! Summing the possible anchors at one prescribed hit requires only the fourth distance moment, including seam crossings. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n L : ℕ} [NeZero n] [NeZero L] {b H : ℕ}
  {A η : ℝ} {I : Type} {P : I → ℝ}
  (o : Index) (z : Site n) (p : ℕ)
  (x : I → Site (L*n)) (m : I → ℕ) (Y : I → Finset (Site n))

def hitCost (L b H p : ℕ) (A η : ℝ) :=
  Real.exp (A*tileCount H) * ((2*(hitRadius L b H:ℝ)+1)^4 * η) * ∑' t, moment p t

theorem hitCost_nn (h : 0 ≤ η) (L b H p : ℕ) (A : ℝ) : 0 ≤ hitCost L b H p A η :=
  mul_nonneg (by positivity) (tsum_nonneg (moment_nn p))

omit [NeZero n] [NeZero L] in
theorem one_shell (h : 0 ≤ η) (t : ℕ) (v : Finset I)
    (hx : ∀ i ∈ v, x i ∈ actualSiteBall (hitRadius L b H * (t+1)) (corner L n o z))
    (price : ∀ u (w : Finset I), (∀ i ∈ w, x i = u) → ∑ i ∈ w, P i ≤ η) :
    ∑ i ∈ v, rate A H p t * P i ≤
      (Real.exp (A*tileCount H) * ((2*(hitRadius L b H:ℝ)+1)^4 * η)) * moment p t := by
  classical
  let U := actualSiteBall (hitRadius L b H * (t+1)) (corner L n o z)
  have q : ∑ i ∈ v, P i ≤ (U.card:ℝ)*η := by
    rw [← Finset.sum_fiberwise_of_maps_to hx]
    refine (Finset.sum_le_sum (fun u _ => price u _ (fun _ e => (Finset.mem_filter.mp e).2))).trans ?_
    simp [U]
  have c : (U.card:ℝ) ≤ (2*(hitRadius L b H:ℝ)+1)^4 * ((t:ℝ)+1)^4 := by
    exact_mod_cast hit_count L b H t (corner L n o z)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_right c h))
    (show 0 ≤ rate A H p t by unfold rate; positivity)).trans_eq ?_
  rw [rate,moment,pow_add]
  ring

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.hitCost
#print axioms XuGap.OccupiedCover.hitCost_nn
#print axioms XuGap.OccupiedCover.one_shell
