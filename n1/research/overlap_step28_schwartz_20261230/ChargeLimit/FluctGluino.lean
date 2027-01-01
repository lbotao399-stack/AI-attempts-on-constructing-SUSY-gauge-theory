import ChargeLimit.FluctCorrection

/-! Positivity of the actual massless fermionic factor on a group neighborhood at each fixed period. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

open Thermal

def pf (V : GaugeField N) := (gluinoIntegral (opposite N) V 0 0).re

lemma pf_one (N : ℕ+) : 0 < pf (1:GaugeField N) := by
  rw [pf,← Vacuum.factor_value (opposite N) (V:=1) trivial_regular]
  exact Vacuum.positive _

lemma total_cont (N : ℕ+) : Continuous (fun V : GaugeField N => linkSq chord V) := by
  unfold linkSq
  exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun x _ =>
    (Gibbs.continuous_chord.comp (continuous_apply (x,d))).pow 2

lemma near (N : ℕ+) : ∀ᶠ V : GaugeField N in 𝓝 1, linkSq chord V < T.radius ∧ 0 < pf V := by
  have hc := (Vacuum.factor_smooth (opposite N) (V:=1) trivial_regular 1).continuousAt
  have ht := ((Laplace.point_cont (Edge N)).tendsto (1:GaugeField N)).eventually
    (hc.eventually (lt_mem_nhds (Vacuum.positive (opposite N))))
  filter_upwards [ht,(total_cont N).continuousAt.eventually (gt_mem_nhds (zero T N))] with V hp h
  have hs := Signed.supported L.valid (positive T h 0).ne'
  refine ⟨h,?_⟩
  rw [pf,← Vacuum.factor_value _ hs]
  exact hp

def marked (c : SU2 → ℝ) (V : GaugeField N) := coefficient c V * pf V

def signedCorrection (c : SU2 → ℝ) (V : GaugeField N) :=
  4 * (Real.log (marked c (1:GaugeField N)) - Real.log (marked c V))

lemma density_pos (h : linkSq chord V < T.radius) (hp : 0 < pf V) (β : ℝ) :
    0 < Signed.density β c V := mul_pos (positive T h β) hp

end ChargeLimit.Fluctuation
