import ChargeLimit.SignedScalar

/-! Exact global pushdown and integrability of the amputated test on the original lattice law. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open Dispersion (probe)

variable (hc : IsCutoff c) (u : Component N → ℂ) (v w : ℂ) (x : Lattice N) (α : Fin 4)

def reduced (β : ℝ) (V : GaugeField N) :=
  vacuum V * probe u (Push.W (wilsonFamily N β hc) (Tree.response β hc v w x α) V)

lemma tame_raw (hb : β ≠ 0) :
    Tame (Equation.raw (opposite N) (wilsonFamily N β hc)
      (fun U => scalar u (Tree.response β hc v w x α U))) := by
  have h := raw_ok (scalar_tame (tame hc hb v w x α) u) 1
  simp only [mul_one] at h
  exact h

lemma scalar_read (hb : β ≠ 0) (V : GaugeField N) :
    berezinOn (Push.F (opposite N) (wilsonFamily N β hc)
      (fun U => scalar u (Tree.response β hc v w x α U)) V) = reduced hc u v w x α β V := by
  have h := tame hc hb v w x α
  have hi := TreeHaar.response (β:=β) hc v w x α
  have he := pair (scalar_tame h u) (scalar_inv hi u) V 1
  simp only [mul_one] at he
  rw [he,reduced,Push.W,Push.W,TreeHaar.fixed_mean (scalar_tame h u) ((scalar_inv hi u).weight _),
    TreeHaar.fixed_mean h (hi.weight _),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun F => ?_)
  simp only [Equation.weight,map_smul,smul_eq_mul,frame_apply,scalar,mul_one,vacuum]
  ring

theorem fine_integrable (hb : β ≠ 0) :
    Integrable (integrand (opposite N) (wilsonFamily N β hc)
      (insert u (Tree.response β hc v w x α))) (gaugeMeasure (N*2)) := by
  have he := Equation.integrable_coeff (tame_raw hc u v w x α hb) berezinOn
  simp only [Equation.read_raw] at he
  rw [funext (scalar_identity hc hb u v w x α)]
  exact he

theorem coarse_integrable (hb : β ≠ 0) :
    Integrable (reduced hc u v w x α β) (gaugeMeasure N) := by
  rw [← funext (scalar_read hc u v w x α hb)]
  exact Equation.integrable_coeff (Push.mean_tame (tame_raw hc u v w x α hb)) berezinOn

theorem numerator (hb : β ≠ 0) :
    latticeIntegral β c (insert u (Tree.response β hc v w x α)) =
      ∫ V, reduced hc u v w x α β V ∂gaugeMeasure N := by
  rw [← funext (scalar_read hc u v w x α hb)]
  change _ = Push.integral _
  rw [← Push.numerator β hc (tame_raw hc u v w x α hb)]
  unfold latticeIntegral
  exact integral_congr_ae (Eventually.of_forall (scalar_identity hc hb u v w x α))

theorem full (hb : β ≠ 0) :
    expectation β c (insert u (Tree.response β hc v w x α)) =
      (∫ V, reduced hc u v w x α β V ∂gaugeMeasure N) /
      (∫ V, partitionC β hc V ∂gaugeMeasure N) := by
  rw [expectation,numerator hc u v w x α hb,Push.empty_word N β hc]
  rfl

end Signed

end ChargeLimit.Thermal
