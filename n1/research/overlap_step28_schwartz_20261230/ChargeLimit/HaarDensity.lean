import ChargeLimit.HaarAverage

/-! The resulting real-coordinate density represents the original normalized product Haar integral exactly. -/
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

def raw (u : Space E) := ∫ x in P.S, D.kernel x u ∂law E

def density (u : Space E) := D.raw u / D.normal

theorem formula (hf : Continuous f) (hl : D.Local f) :
    (∫ x, f x ∂law E) = ∫ u in P.U, D.density u * f (put u) := by
  have h : ContinuousOn (Function.uncurry fun x u => D.kernel x u * f (put u)) (P.S ×ˢ P.U) :=
    D.kernel_on.mul (hf.comp ((put_cont E).comp continuous_snd)).continuousOn
  have hi : Integrable (Function.uncurry fun x u => D.kernel x u * f (put u))
      (((law E).restrict P.S).prod (volume.restrict P.U)) := by
    rw [Measure.prod_restrict]
    exact h.integrableOn_compact (compact_product P)
  apply mul_left_cancel₀ D.normal_pos.ne'
  rw [D.averaged hf hl,integral_integral_swap hi,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro u _
  change (∫ x in P.S, D.kernel x u * f (put u) ∂law E) = D.normal * (D.density u * f (put u))
  rw [integral_mul_const,density,← mul_assoc,mul_div_cancel₀ _ D.normal_pos.ne']
  rfl

lemma kernel_at (hx : x ∈ P.S) (hu : u ∈ P.U) :
    ContinuousAt (fun y => D.kernel y u) x :=
  (D.kernel_cont hx hu).comp (f:=fun y => (y,u)) (x:=x)
    (continuousAt_id.prodMk_nhds continuousAt_const)

lemma kernel_fixed (hu : u ∈ P.U) : ContinuousOn (fun x => D.kernel x u) P.S :=
  fun _ hx => (D.kernel_at hx hu).continuousWithinAt

end Regular.Core

end ChargeLimit.LocalHaar
