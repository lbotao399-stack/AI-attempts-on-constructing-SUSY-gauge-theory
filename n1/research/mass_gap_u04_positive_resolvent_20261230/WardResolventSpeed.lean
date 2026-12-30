import XuGap.WardResolventScale
import XuGap.WardResolventRead

/-!
# The exact infinitesimal mass response on original links

The uniform bound here is for differentiation on a fixed lattice.
The comparison estimates below retain the true trace.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ)

def speed (U : Config n) := density β m 1 t U * reading m 1 t U

theorem speed_nn (ht : 0 < t) (U : Config n) :
    0 ≤ speed β m t U := mul_nonneg (density_nn _ _ _ _ _) (reading_nn _ _ _ ht _)

theorem speed_cont (ht : 0 < t) : Continuous (speed (n := n) β m t) :=
  (density_continuous _ _ _ _).mul (reading_cont _ _ _ ht)

theorem derivative (ht : 0 < t) (U : Config n) (x : ℝ) :
    HasDerivAt (fun y => density β m 1 (scale t y) U)
      (speed β m (scale t x) U) x := by
  by_cases hu : gaugeDensity β U = 0
  · simpa [speed,density,hu] using (hasDerivAt_const (x := x) (0:ℝ))
  rw [speed,reading_eq _ _ _ β U hu]
  simp only [density,mul_assoc]
  exact (scale_deriv (kernel U m) ht x).const_mul _

theorem scale_monotone (ht : 0 < t) (U : Config n) :
    Monotone fun x => density β m 1 (scale t x) U := by
  refine monotone_of_deriv_nonneg (fun x => (derivative β m t ht U x).differentiableAt) ?_
  intro x
  rw [(derivative β m t ht U x).deriv]
  exact speed_nn _ _ _ (scale_pos ht x) U

theorem speed_bound (ht : 0 < t) (U : Config n) {x y : ℝ} (hle : x ≤ y) :
    ‖speed β m (scale t x) U‖ ≤
      density β m 1 (scale t y) U * ((slotCount n:ℝ)/4) := by
  rw [Real.norm_of_nonneg (speed_nn β m _ (scale_pos ht _) U),speed]
  refine mul_le_mul (scale_monotone β m t ht U hle) ?_
    (reading_nn _ _ _ (scale_pos ht _) _) (density_nn _ _ _ _ _)
  rw [reading,first_count]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  simpa only [Fintype.card_fin] using
    (count_range (orderedMatrix (majoranaExtension U m)) 1 _ (scale_pos ht x)).2

#print axioms XuGap.WardResolvent.speed
#print axioms XuGap.WardResolvent.speed_nn
#print axioms XuGap.WardResolvent.speed_cont
#print axioms XuGap.WardResolvent.derivative
#print axioms XuGap.WardResolvent.scale_monotone
#print axioms XuGap.WardResolvent.speed_bound

end XuGap.WardResolvent
