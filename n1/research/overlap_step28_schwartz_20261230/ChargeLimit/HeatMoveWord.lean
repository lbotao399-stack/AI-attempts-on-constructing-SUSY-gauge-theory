import ChargeLimit.HeatWordVectors
import ChargeLimit.ShortMean
import ChargeLimit.TailCoordinates

/-! Slide a real displacement through any regulated word. At no
stage is the flow evaluated on the boundary. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

open Physical.CoreDomain
variable {t : ℝ}

namespace Smeared
variable (B : Smeared K)

theorem move_regular (ht : 0 < t) (hr : 0 < r) (a : X) (f : Test) (v : E) :
    K.move t a (B.regular r f v) =
      ∫ x, f x • K.move (t+r/2) (a+x) (B.point (r/2) (K.move (r/2) (-x) v)) := by
  let L := (K.move t a).comp (ContinuousLinearMap.apply ℂ E v)
  change L (∫ x, f x • B.lifted r x) = _
  rw [← L.integral_comp_comm (B.regular_integrable hr f)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  change f x • (K.move t a * K.move (r/2) x)
    (B.point (r/2) (K.move (r/2) (-x) v)) = _
  rw [K.move_mul ht (half_pos hr)]

end Smeared

namespace Rows
variable (A : Rows K) (V : UnitEnd K)

theorem move_run (n : ℕ) (w : Word) (ht : 0 < t) (a b : X) :
    K.move t (a+b) (A.run (uniform n) w V.vec) =
      K.move t a (A.run (uniform n) (shiftWord b w) V.vec) := by
  induction w generalizing t a with
  | nil =>
    exact (K.constant V.fixed _ (front_mem ht (a+b))).trans
      (K.constant V.fixed _ (front_mem ht a)).symm
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    change K.move t (a+b) ((A l).regular (node n) f (A.run (uniform n) w V.vec)) =
      K.move t a ((A l).regular (node n) (push b 1 f)
        (A.run (uniform n) (shiftWord b w) V.vec))
    rw [(A l).move_regular ht (node_pos n),(A l).move_regular ht (node_pos n)]
    conv => rhs; rw [← integral_add_left_eq_self _ b]
    apply integral_congr_ae
    filter_upwards with x
    rw [push_translate,add_sub_cancel_left,← ih (half_pos (node_pos n)),
      show -(b+x)+b = -x by abel,add_assoc]

end Rows

namespace Reflected
variable (ha : Reflected A) (V : UnitEnd K)
include ha

theorem move_vector (w : Word) (ht : 0 < t) (a b : X) :
    K.move t (a+b) (A.vector V w) = K.move t a (A.vector V (shiftWord b w)) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (((K.move t (a+b)).continuous.tendsto _).comp (ha.vector_limit V shrinks_uniform w))
    (((K.move t a).continuous.tendsto _).comp
      (ha.vector_limit V shrinks_uniform (shiftWord b w))) ?_
  exact Eventually.of_forall fun n => A.move_run V n w ht a b

theorem translation (w : Word) (ht : 0 < t) (b : X) :
    K.move t b (A.vector V w) = K.act (tick t) (A.vector V (shiftWord b w)) := by
  simpa using ha.move_vector V w ht 0 b

end Reflected
end ChargeLimit.Heat
