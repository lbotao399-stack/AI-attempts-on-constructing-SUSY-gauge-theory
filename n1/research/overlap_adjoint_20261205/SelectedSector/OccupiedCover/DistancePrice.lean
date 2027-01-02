import OccupiedCover.CompleteSupport
import OccupiedCover.LiftCenter

/-! A prescribed site hit constrains the physical fine anchor. The only volume used is that of the lifted native ball. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {n L d a b : ℕ} [NeZero n] [NeZero L]
    {X : Fin d → ActualFiniteSU2OverlapU01.Site (L*n)} {D : Fin d → chains (L*n)}
    {s : Finset (Site (L*n))}

theorem discard_width {v T : ℕ} (h : L * v ≤ T * (L+a)) :
    v ≤ T*(a+1) := by
  have p := Nat.pos_of_ne_zero (NeZero.ne L)
  refine Nat.le_of_mul_le_mul_left (h.trans ?_) p
  calc
    T * (L+a) ≤ T * (L+L*a) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ p) _)
    _ = L * (T*(a+1)) := by ring

def hitRadius (L b H : ℕ) := L*(tileCount H * (2*b+1)+1)

theorem hit_anchor (o : Index) {v : Finset (Site n)} {H : ℕ}
    {z : Site n} {x : Site (L*n)}
    (hz : z ∈ v) (hx : parent L n o x ∈ v)
    (h : L * coverNumber b v ≤ tileCount H * (L+a)) :
    x ∈ actualSiteBall (hitRadius L b H * (a+1)) (corner L n o z) := by
  have d := (cover_span hz hx b).le.trans
    (Nat.mul_le_mul_right _ (discard_width h))
  refine distInBall _ _ _ ((window_lift o d).trans ?_)
  unfold hitRadius
  rw [Nat.mul_assoc L]
  refine Nat.mul_le_mul_left _ ?_
  rw [Nat.add_mul,one_mul]
  rw [mul_right_comm (tileCount H) (a+1) (2*b+1)]
  omega

omit [NeZero n] in
theorem hit_count (L b H a : ℕ) (x : Site n) :
    (actualSiteBall (hitRadius L b H * (a+1)) x).card ≤
      (2*hitRadius L b H + 1)^4 * (a+1)^4 := by
  refine (ballCard _ _).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by rw [add_mul,one_mul,mul_assoc]; omega) _

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.discard_width
#print axioms XuGap.OccupiedCover.hitRadius
#print axioms XuGap.OccupiedCover.hit_anchor
#print axioms XuGap.OccupiedCover.hit_count
