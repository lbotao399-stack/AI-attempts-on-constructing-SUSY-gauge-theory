import ChargeLimit.HaarTransport

/-! Average over the group translation parameter, using right invariance of the finite product law. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

namespace Regular.Core
variable {P : Regular E} (D : P.Core) {f : Links E → ℝ}

lemma invariant (hf : Continuous f) (y : Links E) :
    (∫ x, f (x * y) ∂law E) = ∫ x, f x ∂law E := by
  conv_rhs =>
    rw [← (Haar.right y).map_eq,integral_map (Haar.right y).measurable.aemeasurable
      hf.aestronglyMeasurable]

lemma averaged (hf : Continuous f) (hl : D.Local f) :
    D.normal * (∫ x, f x ∂law E) =
      ∫ x in P.S, ∫ u in P.U, D.kernel x u * f (put u) ∂volume ∂law E := by
  calc
    _ = ∫ v, ∫ x, D.test f x v ∂law E ∂volume := by
      simp only [test,integral_const_mul,invariant hf,integral_mul_const,normal]
    _ = ∫ x, ∫ v, D.test f x v ∂volume ∂law E := (integral_integral_swap (D.test_int hf)).symm
    _ = ∫ x in P.S, ∫ v, D.test f x v ∂volume ∂law E := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have h (v : Space E) : D.test f x v = 0 :=
        by_contra fun he => hx (D.inward hl he).1
      simp only [h,integral_zero]
    _ = _ := setIntegral_congr_fun measurableSet_closedBall fun _ hx => D.change hl hx

lemma compact_product (P : Regular E) : IsCompact (P.S ×ˢ P.U) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

lemma kernel_on : ContinuousOn (Function.uncurry D.kernel) (P.S ×ˢ P.U) :=
  fun _ h => (D.kernel_cont h.1 h.2).continuousWithinAt

end Regular.Core

end ChargeLimit.LocalHaar
