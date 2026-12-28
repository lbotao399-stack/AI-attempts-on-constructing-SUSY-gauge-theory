import XuGap.ApartRegions
import XuGap.AxisMotion
import XuGap.ShortSeed
import XuGap.ActualScalarSpatialCenter
noncomputable section
open Set Metric Filter Topology
namespace XuGap

theorem actualClosedBall_shift_subset {E : Type*} [NormedAddCommGroup E]
    (x d : E) {r R : ℝ} (h : ‖d‖+r≤R) : closedBall (x+d) r ⊆ closedBall x R := by
  intro y hy
  rw [mem_closedBall,dist_eq_norm] at hy ⊢
  have he : y-x=(y-(x+d))+d := by abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hy le_rfl).trans (by rw [add_comm]; exact h))

theorem actualShortSeed_axis_bound (f : ShortSeed (1/16)) {r : ℝ} (hr : 0≤r)
    {a : ℝ} (ha : f.f a≠0) : ‖(a*r) • axis 0‖≤r/16 := by
  have h : a ∈ closedBall (0:ℝ) (1/16) := f.support ha
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at h
  rw [norm_smul,time_axis_norm,mul_one,norm_mul,Real.norm_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using h) hr).trans_eq (by ring)

theorem actualSameCore_remote_apart (f : ShortSeed (1/16)) {r : ℝ} (hr : 0<r)
    {x y : Momentum} (h : apart (closedBall x (4*r)) (closedBall y (4*r)))
    {a b : ℝ} (ha : f.f a≠0) (hb : f.f b≠0) :
    apart (closedBall x r) (closedBall (y+(b*r) • axis 0- (a*r) • axis 0) r) := by
  apply apart_mono h (closedBall_subset_closedBall (by linarith))
  rw [add_sub_assoc]
  apply actualClosedBall_shift_subset
  have h1 := actualShortSeed_axis_bound f hr.le ha
  have h2 := actualShortSeed_axis_bound f hr.le hb
  have hh := (norm_sub_le ((b*r) • axis 0) ((a*r) • axis 0)).trans (add_le_add h2 h1)
  exact (add_le_add_right hh r).trans (by linarith only [hr])

theorem actualSameCore_near_apart (f : ShortSeed (1/16)) {r : ℝ} (hr : 0<r)
    {x y : Momentum} (h : apart (closedBall x (4*r)) (closedBall y (4*r))) (j : Fin 4) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ a b : ℝ, f.f a≠0 → f.f b≠0 →
      apart (closedBall (x+(τ • axis j+(a*r) • axis 0)) r)
        (closedBall (y+(b*r) • axis 0) r) := by
  obtain ⟨δ,hδ,hs⟩ := actual_small_smul_radius (axis j) hr
  filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ,hδ⟩] with τ hτ
  intro a b ha hb
  have hτ' := hs τ hτ.1 hτ.2
  have h1 := actualShortSeed_axis_bound f hr.le ha
  have h2 := actualShortSeed_axis_bound f hr.le hb
  apply apart_mono h
  · apply actualClosedBall_shift_subset
    have hh := (norm_add_le (τ • axis j) ((a*r) • axis 0)).trans (add_le_add hτ' h1)
    exact (add_le_add_right hh r).trans (by linarith only [hr])
  · apply actualClosedBall_shift_subset
    exact (add_le_add_right h2 r).trans (by linarith only [hr])

#print axioms XuGap.actualClosedBall_shift_subset
#print axioms XuGap.actualShortSeed_axis_bound
#print axioms XuGap.actualSameCore_remote_apart
#print axioms XuGap.actualSameCore_near_apart
end XuGap
