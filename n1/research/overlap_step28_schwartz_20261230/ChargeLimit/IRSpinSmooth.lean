import ChargeLimit.IRRegular

/-! Smooth compositional rules for the physical spin representation and its symbols. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {f g : E → Phase} {a : E → ℝ} {U W : E → Space}

def spinMap : Spin →ₗ[ℝ] Screening.Block where
  toFun := spin
  map_add' _ _ := Screening.prod_add _ _ _
  map_smul' _ _ := Screening.prod_scale _ _ _

lemma spin_smooth {M : E → Spin} (h : ContDiffAt ℝ ∞ M x) :
    ContDiffAt ℝ ∞ (fun x => spin (M x)) x :=
  spinMap.toContinuousLinearMap.contDiff.contDiffAt.comp x h

lemma cast_smooth : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
lemma re_smooth : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff

lemma slash_smooth : ContDiff ℝ ∞ slash := by
  have hc := cast_smooth
  unfold slash
  fun_prop

lemma sine_smooth : ContDiff ℝ ∞ sine := by
  apply contDiff_pi.mpr
  intro i
  exact Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ i)

lemma mass_smooth : ContDiff ℝ ∞ mass := by
  have hc := re_smooth
  unfold mass defect Dispersion.decrement
  fun_prop

lemma radius_smooth (hf : ContDiffAt ℝ ∞ f x) (hu : Dispersion.Unitary (f x)) :
    ContDiffAt ℝ ∞ (fun x => Dispersion.radius (f x)) x := by
  have h : ContDiff ℝ ∞ energy := by
    have hm := mass_smooth
    have hs := sine_smooth
    unfold energy
    fun_prop
  exact (h.contDiffAt.comp x hf).sqrt (zero_lt_one.trans_le hu.gap).ne'

lemma block_smooth (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun x => Dispersion.block (f x)) x :=
  ((mass_smooth.contDiffAt.comp x hf).smul contDiffAt_const).add
    ((slash_smooth.comp sine_smooth).contDiffAt.comp x hf)

end ChargeLimit.Infrared
