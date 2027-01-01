import ChargeLimit.Bulk.Comparison
import ChargeLimit.ForceCoarse

/-! Exponential tilt of the pure law paid for by the full massless denominator. Retain the finite-volume term explicitly. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

def charge (H : Estimates c) (N : ℕ+) (β : ℝ) :=
  (2*H.K + 72*Real.log 2) * count N + 6*Real.log β

lemma half_beta (H : Estimates c) (hb : 2*H.threshold ≤ β) :
    0 < β ∧ H.threshold ≤ β/2 ∧ H.threshold ≤ β := by
  have h := H.large
  constructor
  · linarith
  constructor <;> linarith

lemma half_log (H : Estimates c) (N : ℕ+) (hb : 2*H.threshold ≤ β) :
    β/2*(faces N).card + Real.log (bosonic N (β/2) c) ≤
      charge H N β + Real.log (fermionic N β c) := by
  obtain ⟨hp,h₁,h₂⟩ := half_beta H hb
  have hu := (H.bound N h₁).2
  have hl := (H.bound N h₂).1
  unfold bulkTerm at hu hl
  rw [Real.log_div hp.ne' (by norm_num)] at hu
  rw [charge,face_count,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hu,hl,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

def tilt (β : ℝ) (U : GaugeField (N*2)) := β/2 * action U

lemma action_cont (N : ℕ+) : Continuous (action (N:=N)) := by
  have hh : Continuous Force.energy := by
    have he : Force.energy = fun g => Force.chord g ^ 2 / 2 :=
      funext fun g => by linarith only [Force.energy_eq g]
    rw [he]
    exact (Gibbs.continuous_chord.pow 2).div_const _
  refine continuous_finsetSum _ fun p _ => hh.comp ?_
  unfold Force.loop plaquette
  fun_prop

lemma tilt_cont (N : ℕ+) (β : ℝ) : Continuous (tilt (N:=N) β) :=
  continuous_const.mul (action_cont _)

lemma tilt_weight (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    Real.exp (tilt β U) * wilsonWeight β c U =
      fieldFactor N (β/2) * wilsonWeight (β/2) c U := by
  rw [Laplace.weight_eq β hc,Laplace.weight_eq (β/2) hc,
    fieldFactor,tilt,← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

end ChargeLimit.Bulk
