import ChargeLimit.ProbeStation
import ChargeLimit.ProbeRules
import ChargeLimit.GasProduct

/-! The action derivatives cost the total squared displacement, with no power of the volume. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}


open Gibbs (distSq m)

lemma phase_control :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N : ℕ+} (Y : Links (Free N)) (X : Chart.Field N), ‖X‖ ≤ 1 →
      Jet (phase Y) X (C * distSq Y 1) 1 := by
  obtain ⟨A,hA,ha⟩ := local_energy term_smooth
  refine ⟨A*6,by linarith,fun {N} Y X hx => ?_⟩
  let u : Face N → Chart.Field N → ℝ := fun p z => residual term (readL p z,stamp p Y)
  have hu (p : Face N) : Jet (u p) X (A * ‖stamp p Y‖^2) 1 :=
    Jet.read (read_small p) (ha (readL p X) ((Chart.read_le p X).trans hx) _ (stamp_cap p Y))
  refine (Jet.sum (faces N) (fun p _ => hu p)).mono ?_ le_rfl
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (stamp_total Y) (zero_le_one.trans hA)

lemma zero_field (N : ℕ+) : Centered (0:Chart.Field N) :=
  centered (V:=1) (by rw [Chart.field_zero,Fluctuation.unit])

lemma phase_zero (Y : Links (Free N)) : phase Y 0 = action 1 Y := by
  rw [phase_eq (zero_field N),FreeHessian.shifted,FreeHessian.shifted,Chart.field_zero,
    one_mul,one_mul,← action,← action,cold,sub_zero]

lemma gap (Y : Links (Free N)) : distSq Y 1 ≤ 128 * phase Y 0 := by
  rw [phase_zero,action,← Gibbs.exact_distance (1:GaugeField N),Laplace.unit]
  have h := Forest.exact_fiber (TreeHaar.fixed 1 Y) (TreeHaar.product 1 Y)
  rw [Tree.wilson] at h
  change Forest.linkSq chord (fill (1:GaugeField N) Y) ≤ _
  linarith only [h]

lemma m_one (N : ℕ+) : 1 ≤ (m N:ℝ) := by
  exact_mod_cast Nat.one_le_of_lt (show 0 < m N by exact_mod_cast Gibbs.m_pos N)

end ChargeLimit.Laplace.Probe
