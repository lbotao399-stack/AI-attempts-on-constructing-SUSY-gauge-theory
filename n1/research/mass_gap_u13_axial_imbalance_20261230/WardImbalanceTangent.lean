import XuGap.WardImbalanceOccurrence

/-!
# An alternative probability test with fourth-moment slack
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

theorem moment_nn : 0 ≤ moment r m :=
  integral_nonneg fun _ => sq_nonneg _

variable (hm : 0 < m)
include hm

theorem mean_tangent (L : ℝ) :
    2*L*moment r m ≤ fourth r m + L^2 * event r m := by
  rw [moment,fourth,event,← integral_const_mul,← integral_const_mul,
    ← integral_add (fourth_int r m hm) ((occ_int r m hm).const_mul (L^2))]
  exact integral_mono ((sq_int r m hm).const_mul _)
    ((fourth_int r m hm).add ((occ_int r m hm).const_mul _))
    (fun U => tangent (indexValue r U) L)

theorem small_event_bound {E : ℝ} (he : 0 ≤ E) (hp : event r m ≤ 1/6)
    (hw : fourth r m ≤ 3*(moment r m)^2 + 16*moment r m + E) :
    moment r m ≤ 32*event r m + E/8 :=
  absorption (moment_nn r m) he hp hw (mean_tangent r m hm)

#print axioms XuGap.WardImbalance.moment_nn
#print axioms XuGap.WardImbalance.mean_tangent
#print axioms XuGap.WardImbalance.small_event_bound

end XuGap.WardImbalance
