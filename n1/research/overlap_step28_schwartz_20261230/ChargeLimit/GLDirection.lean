import ChargeLimit.GLPrice
import ChargeLimit.IRCoefficient

/-! Direction along external momentum on the two-parameter chart of the reference trace. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

abbrev Base := ℝ × ℝ × Space
abbrev Data := Base × ℝ
variable {F : Data → ℝ} {p : Data}

def slide (p : Data) (t : ℝ) : Data := (p.1,t)
def dir (F : Data → ℝ) (p : Data) := fderiv ℝ F p (0,1)

lemma dir_smooth (h : ContDiffAt ℝ ∞ F p) : ContDiffAt ℝ ∞ (dir F) p :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

lemma slide_deriv (p : Data) (t : ℝ) :
    HasDerivAt (slide p) (0,1) t :=
  (hasDerivAt_const t p.1).prodMk (hasDerivAt_id' t)

lemma direction (h : ContDiffAt ℝ ∞ F (slide p t)) :
    HasDerivAt (fun s => F (slide p s)) (dir F (slide p t)) t :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (slide_deriv p t)

lemma dir_near (h : ContDiffAt ℝ 2 F (slide p t)) :
    deriv (fun s => F (slide p s)) =ᶠ[𝓝 t] fun s => dir F (slide p s) := by
  filter_upwards [(slide_deriv p t).continuousAt.eventually (h.eventually (by norm_num))] with y hy
  exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y (slide_deriv p y)).deriv

lemma twice (h : ContDiffAt ℝ ∞ F (slide p t)) :
    deriv (deriv (fun s => F (slide p s))) t = dir (dir F) (slide p t) := by
  have hh := h.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))
  rw [(dir_near hh).deriv_eq,(direction (dir_smooth h)).deriv]

def model (i j : Fin 4) (p : Data) := total i j p.1.1 p.1.2.1 p.1.2.2 p.2

theorem model_smooth (i j : Fin 4) (hs : Safe r h u) :
    ContDiffAt ℝ ∞ (model i j) ((r,h,u),0) := by
  have y : Point ((r,h,u),0) (fun z : Data => z.1.1) (fun z => z.1.2.1)
      (fun z => z.1.2.2) (fun z => z.2 • axis j) r h u :=
    ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop,rfl,rfl,rfl,zero_smul ℝ _⟩
  unfold model total
  exact ContDiffAt.sum fun c _ => charged_s (charge c) i hs y

end ChargeLimit.VectorLoop
