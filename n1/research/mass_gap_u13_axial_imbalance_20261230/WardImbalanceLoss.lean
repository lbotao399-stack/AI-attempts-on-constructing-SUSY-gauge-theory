import XuGap.WardImbalanceModulo
import XuGap.WardImbalanceOccurrence

/-!
# Exact modulus-eight loss on the original law
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def bias := 1 - signal r m

variable (hm : 0 < m)
include hm

theorem loss_int :
    Integrable (fun U => loss (indexValue r U)) (law r m) :=
  integrable_charge r m hm (f := loss) (by unfold loss wave; fun_prop)

theorem bias_eq : bias r m = ∫ U, loss (indexValue r U) ∂law r m := by
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  have hw := integrable_charge r m hm (f := wave) (by unfold wave; fun_prop)
  unfold loss bias
  rw [signal_eq r m hm,integral_sub (integrable_const _) hw,integral_const]
  simp

theorem bias_nn : 0 ≤ bias r m := by
  rw [bias_eq r m hm]
  exact integral_nonneg fun _ => loss_nonneg _

theorem bias_le_event : bias r m ≤ 2 * event r m := by
  rw [bias_eq r m hm,event,← integral_const_mul]
  exact integral_mono (loss_int r m hm) ((occ_int r m hm).const_mul _)
    (fun _ => loss_charge _)

theorem bias_le_moment : 2 * bias r m ≤ moment r m := by
  linarith only [event_le r m hm,bias_le_event r m hm]

theorem bias_four (hj : ∀ U, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U) :
    bias r m = 2 * ∫ U, occupied (((indexValue r U)%8:ℤ):ℝ) ∂law r m := by
  rw [bias_eq r m hm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [admitted r.beta m r.geometry.even] with U hu
  exact loss_four _ (hj U hu)

#print axioms XuGap.WardImbalance.bias
#print axioms XuGap.WardImbalance.loss_int
#print axioms XuGap.WardImbalance.bias_eq
#print axioms XuGap.WardImbalance.bias_nn
#print axioms XuGap.WardImbalance.bias_le_event
#print axioms XuGap.WardImbalance.bias_le_moment
#print axioms XuGap.WardImbalance.bias_four

end XuGap.WardImbalance
