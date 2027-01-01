import ChargeLimit.GibbsRead
import ChargeLimit.GibbsProduct
import ChargeLimit.GibbsUpper

/-! Read the two Gaussian comparisons in the actual independent free links. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

def weight (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) (F : Links (Free N)) :=
  wilsonWeight β c (fill V F)

def peak (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) := Optimum.maximum β hc V

lemma weight_nonneg (hc : IsCutoff c) (β : ℝ) (V : GaugeField N) (F : Links (Free N)) :
    0 ≤ weight β c V F := (wilsonFamily N β hc).nonneg _

lemma full (h : F ∈ Laplace.cap G r) (hr : 0 < r) (V : GaugeField N) (e : Edge (N*2)) :
    ‖(fill V F e).val - (fill V G e).val‖ < r := by
  rcases TreeHaar.cases_edge e with ⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
  · simpa only [TreeHaar.branch_fill,sub_self,norm_zero] using hr
  · simpa only [TreeHaar.last,sub_self,norm_zero] using hr
  rw [TreeHaar.free,TreeHaar.free]
  exact (Laplace.mem_cap hr).mp h p

lemma lower_exp {a b d C : ℝ} (hb : 0 < β) (ha : 0 < a) (hp : 0 < b)
    (h : 4/β * (Real.log b - Real.log a) ≤ C * d) :
    b * Real.exp (-(C/4)*β*d) ≤ a := by
  apply (Real.log_le_log_iff (mul_pos hp (Real.exp_pos _)) ha).mp
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  field_simp at h ⊢
  linarith

lemma closed (R : GaugeField (N*2)) (hf : Forest.Fixed R) (hp : fermionLinks R = V) :
    fill V (TreeHaar.read R) = R := by
  rw [← hp,TreeHaar.fill_read,hf.reduce_eq]

structure Pinned (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) (a A b : ℝ)
    (G : Links (Free N)) : Prop where
  maximal : weight β c V G = peak β hc V
  pos : 0 < peak β hc V
  high : ∀ F, weight β c V F ≤ peak β hc V * Real.exp (-a*β*distSq F G)
  low : ∀ F ∈ Laplace.cap G b, peak β hc V * Real.exp (-(A*β)*distSq F G) ≤ weight β c V F

end ChargeLimit.Gibbs
