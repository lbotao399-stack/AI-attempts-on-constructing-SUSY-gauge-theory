import ChargeLimit.HeatWordRead
import ChargeLimit.WordPairing

/-! Only the real fronts and the initial compact spatial forms carry
adjoint hypotheses. Point fields and spacetime integrals inherit them. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

structure Reflected (A : Rows K) : Prop where
  move : ∀ t, 0 < t → ∀ x, star (K.move t x) = K.move t (-x)
  row : ∀ (l : Paper.Field) e, Scale e → ∀ f : Heat.Profile, HasCompactSupport (⇑f) →
    star ((A l).read e f) =
      ∑ j, conjugation l j • (A j).read e (f.postcompCLM Complex.conjCLE.toContinuousLinearMap)

lemma mollifier_real (hr : 0 < r) :
    (mollifier r).postcompCLM Complex.conjCLE.toContinuousLinearMap = mollifier r := by
  ext x
  change star (mollifier r x) = _
  simp [mollifier_apply hr,unitProfile_apply]

namespace Reflected
variable (ha : Reflected A)
include ha

theorem point (hr : Scale r) (l : Paper.Field) :
    star ((A l).point r) = ∑ j, conjugation l j • (A j).point r := by
  refine tendsto_nhds_unique_of_eventuallyEq ((A l).limit hr).star
    (tendsto_finsetSum _ fun j _ => ((A j).limit hr).const_smul (conjugation l j)) ?_
  filter_upwards [eventually_scale] with e he
  change star ((A l).read r (mollifier e)) = _
  rw [ha.row l r hr _ (mollifier_compact he.1),mollifier_real he.1]
  rfl

theorem lifted (hr : Scale r) (l : Paper.Field) (x : X) :
    star ((A l).lifted r x) = ∑ j, conjugation l j • (A j).lifted r x := by
  have hs : Scale (r/2) := ⟨half_pos hr.1,(half_lt_self hr.1).le.trans hr.2⟩
  simp only [Smeared.lifted,Flow.dress,star_mul,ha.move _ hs.1,neg_neg,ha.point hs,
    Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,mul_assoc]

theorem regular (hr : Scale r) (l : Paper.Field) (f : Test) :
    star ((A l).regular r f) = ∑ j, conjugation l j • (A j).regular r (mirror f) := by
  have hh := (starL' ℝ : EndOp E ≃L[ℝ] EndOp E).toContinuousLinearMap.integral_comp_comm
    ((A l).regular_integrable hr.1 f)
  change (∫ x, star (f x • (A l).lifted r x)) = star ((A l).regular r f) at hh
  rw [← hh]
  calc
    _ = ∫ x, ∑ j, conjugation l j • (mirror f x • (A j).lifted r x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [star_smul,ha.lifted hr l,Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    _ = _ := by
      have hi (j : Paper.Field) : Integrable (fun x =>
          conjugation l j • (mirror f x • (A j).lifted r x)) :=
        ((A j).regular_integrable hr.1 (mirror f)).smul (conjugation l j)
      rw [integral_finsetSum _ fun j _ => hi j]
      simp only [integral_smul,Smeared.regular]

theorem pair (hr : Scale r) (l : Paper.Field) (f : Test) (v u : E) :
    ⟪(A l).regular r f v,u⟫_ℂ =
      ∑ j, conjugation l j * ⟪v,(A j).regular r (mirror f) u⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ha.regular hr,sum_apply,inner_sum]
  simp only [smul_apply,inner_smul_right]

end Reflected
end ChargeLimit.Heat
