import ChargeLimit.ResponseContinuous

/-! A parameter direction in an ambient Banach space. Two continuous ambient derivatives supply the joint Taylor data on any continuous background. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

namespace Taylor
variable {X : Type} [TopologicalSpace X] {f : ℝ → X → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g : ℝ × E → ℝ} {B : X → E}

def along (g : ℝ × E → ℝ) (z : ℝ × E) := fderiv ℝ g z (1,0)

lemma along_eq (hg : Differentiable ℝ g) (x : E) :
    _root_.deriv (fun t => g (t,x)) = fun t => along g (t,x) := by
  funext t
  have ht : HasDerivAt (fun u => (u,x)) ((1:ℝ),(0:E)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact ((hg (t,x)).hasFDerivAt.comp_hasDerivAt t ht).deriv

lemma along_smooth (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (along g) :=
  (hg.fderiv_right (by norm_num : (1:WithTop ENat) + 1 ≤ 2)).clm_apply contDiff_const

def family (g : ℝ × E → ℝ) (B : X → E) (t : ℝ) (x : X) := g (t,B x)

omit [TopologicalSpace X] in
lemma regular (hg : ContDiff ℝ 2 g) (B : X → E) (x : X) :
    ContDiff ℝ 2 (fun t => family g B t x) :=
  hg.comp (contDiff_id.prodMk contDiff_const)

lemma first_cont (hg : ContDiff ℝ 2 g) (hb : Continuous B) :
    Continuous (first (family g B)) := by
  have he : first (family g B) = fun x => along g (0,B x) :=
    funext fun x => congrFun (along_eq (hg.differentiable (by norm_num)) (B x)) 0
  rw [he]
  exact (along_smooth hg).continuous.comp (continuous_const.prodMk hb)

lemma second_cont (hg : ContDiff ℝ 2 g) (hb : Continuous B) :
    Continuous (fun z : ℝ × X => second (family g B) z.1 z.2) := by
  have hd := hg.differentiable (by norm_num)
  have hd' := (along_smooth hg).differentiable one_ne_zero
  have he (t : ℝ) (x : X) : second (family g B) t x = along (along g) (t,B x) / 2 := by
    rw [second,iteratedDeriv_succ,iteratedDeriv_one]
    simp only [family,along_eq hd,along_eq hd']
  simp only [he]
  have hh : Continuous (along (along g)) :=
    ((along_smooth hg).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (hh.comp (continuous_fst.prodMk (hb.comp continuous_snd))).div_const _

lemma rem_cont (hg : ContDiff ℝ 2 g) (hb : Continuous B) :
    Continuous (fun z : ℝ × X => rem (family g B) z.1 z.2) :=
  continuous (regular hg B) (hg.continuous.comp (continuous_fst.prodMk
    (hb.comp continuous_snd))) (first_cont hg hb) (second_cont hg hb)

end Taylor

end ChargeLimit.Thermal
