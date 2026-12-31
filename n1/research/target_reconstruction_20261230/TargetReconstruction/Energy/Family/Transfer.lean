import TargetReconstruction.Energy.Family.Data
import TargetReconstruction.Energy.Family.Tail
import TargetReconstruction.Energy.Real.Both

/-! The clipped transfer for a sequence of schedules. The box `i + k` of the schedule `l` and the box `i` of the schedule `l + 1` are one lattice, so the window needs one set of constants for all `l`. The single schedule is `real_transfer` of #2558 (Guo Shaoyang). -/

namespace TargetReconstruction.Energy
noncomputable section
open Set Filter SlopeSelection RealSlopes

variable {M A c D : ℝ} {X : LatticeDag.Energy.Model}

theorem SliceData.real_data (g : SliceData M A c D X) : RealData X where
  R := g.R
  lo := g.lo
  hi := g.hi
  C₁ := g.C₁
  space := g.space
  kpos := g.kpos
  volume_one := g.volume_one
  volume_step := g.volume_step
  size := ⟨M, g.size⟩
  point := ⟨A, g.point⟩
  real := g.real
  ratio := g.ratio
  twist := g.twist
  magnetic := ⟨A, g.magnetic⟩
  smooth := g.smooth
  rate := ⟨c, g.cpos, D, g.rate⟩
  sign := g.sign

/-- The positive part of the loss vanishes for every schedule. -/
theorem FamilyData.positive {X : Family} (g : FamilyData X) (l : ℕ) : Vanishes (positiveLoss (X.slice l).slope) := by
  obtain ⟨M, A, c, D, s⟩ := g.slices
  have h l := (s l).real_data
  have hcD : c ≤ D := real_slopes_le (h 0) ((s 0).rate 0 0)
  have hD : 0 < D := (s 0).cpos.trans_le hcD
  have hk : 0 < c / D := div_pos (s 0).cpos hD
  have cert l := real_depth_control (h l) ⟨(s l).size, (s l).magnetic⟩ hk
  let w : Window := ⟨X.lo, X.hi, X.C₁, c / D, priceOf (X.slice 0).slope M A (c / D), rise X.R, heightOf (X.slice 0).slope M A,
    priceOf_nonneg (h 0) M A hk, (div_le_one hD).2 hcD, (h 0).C₁, (h 0).space⟩
  choose G hG using cert
  let Y (l i N : ℕ) : Sample w := ⟨depth (X.slice l).slope i N, speed (X.slice l).slope i N, G l i N, hG l i N⟩
  have chain : LateChain Y X.k X.K := by
    intro l i
    filter_upwards [g.step l i] with N hN
    obtain ⟨ξ, t, e⟩ := real_beta_shift (h l) (s l).cpos ((s l).rate (i + X.k) N) ((s (l + 1)).rate i (N + X.K)) hN.2
    refine ⟨ξ, t, fun x hx => ⟨(e x hx).1, ?_⟩⟩
    have hx' := real_right_sub (h l) hx
    have p : 0 ≤ depth (X.slice l).slope (i + X.k) N x := (hG l _ _).positive x hx'
    have eq := real_depth_step (h l) (h (l + 1)) hx' (t.into hx) hN.1 (offset_move (X.slice l).slope i N) (e x hx).2
    apply le_of_mul_le_mul_right _ (real_vpos (h (l + 1)) i)
    change 2 * depth (X.slice l).slope (i + X.k) N x * X.V i ≤ depth (X.slice (l + 1)).slope i (N + X.K) (ξ x) * X.V i
    refine le_trans ?_ eq.le
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((s l).volume_step i) p
  have small l : Vanishes (Bad (Y l)) := real_negative_vanishes (h l)
  exact clipped_vanishes_family chain small l

end
end TargetReconstruction.Energy
