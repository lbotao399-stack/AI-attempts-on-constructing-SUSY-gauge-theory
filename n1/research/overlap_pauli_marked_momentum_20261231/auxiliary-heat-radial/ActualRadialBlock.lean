import ActualSiteBlocksHS
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth radial truncation of the COMPLETE physical site block.
The input parameter is the SQUARED inner Hilbert–Schmidt radius.
The plateau includes its boundary, and the outer radius is twice
the inner radius. No pointwise clipping of individual paths/entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Radial
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ContDiff

def radialFactor (r2:ℝ) (B:SiteBlock) : ℝ :=
  1-Real.smoothTransition ((hsSq B-r2)/(3*r2))

def radialTrunc (r2:ℝ) (B:SiteBlock) : SiteBlock := radialFactor r2 B • B

theorem radialFactor_nonneg (r2:ℝ) (B:SiteBlock) : 0≤radialFactor r2 B :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem radialFactor_le_one (r2:ℝ) (B:SiteBlock) : radialFactor r2 B≤1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem radialFactor_one {r2:ℝ} (hr:0<r2) (B:SiteBlock) (h:hsSq B≤r2) :
    radialFactor r2 B=1 := by
  unfold radialFactor
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)),sub_zero]

theorem radialFactor_zero {r2:ℝ} (hr:0<r2) (B:SiteBlock) (h:4*r2≤hsSq B) :
    radialFactor r2 B=0 := by
  unfold radialFactor
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0<3*r2)).mpr (by linarith)),sub_self]

theorem radialTrunc_eq {r2:ℝ} (hr:0<r2) (B:SiteBlock) (h:hsSq B≤r2) :
    radialTrunc r2 B=B := by rw [radialTrunc,radialFactor_one hr B h,one_smul]

theorem radialTrunc_outer_zero {r2:ℝ} (hr:0<r2) (B:SiteBlock) (h:4*r2≤hsSq B) :
    radialTrunc r2 B=0 := by rw [radialTrunc,radialFactor_zero hr B h,zero_smul]

theorem radialTrunc_zero (r2:ℝ) : radialTrunc r2 0=0 := by simp [radialTrunc]

theorem radialTrunc_hsSq_le {r2:ℝ} (hr:0<r2) (B:SiteBlock) :
    hsSq (radialTrunc r2 B)≤4*r2 := by
  by_cases h:4*r2≤hsSq B
  · rw [radialTrunc_outer_zero hr B h,hsSq_zero]; positivity
  · have hq : radialFactor r2 B^2≤1 := (sq_le_one_iff_abs_le_one _).mpr
      (by rw [abs_of_nonneg (radialFactor_nonneg _ _)]; exact radialFactor_le_one _ _)
    rw [radialTrunc,hsSq_smul]
    exact (mul_le_of_le_one_left (hsSq_nonneg B) hq).trans (le_of_not_ge h)

theorem radialTrunc_hsNorm_le {r2:ℝ} (hr:0<r2) (B:SiteBlock) :
    hsNorm (radialTrunc r2 B)≤2*Real.sqrt r2 := by
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [hsNorm_sq,mul_pow,Real.sq_sqrt hr.le]
  norm_num; exact radialTrunc_hsSq_le hr B

theorem radialTrunc_star (r2:ℝ) (B:SiteBlock) :
    radialTrunc r2 (star B)=star (radialTrunc r2 B) := by
  unfold radialTrunc radialFactor
  rw [hsSq_star,StarModule.star_smul]
  rfl

/-- Site block entries are actual continuous linear coordinates. -/
def blockEntryCLM (p q:Fiber) : SiteBlock→L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun A=>A p q
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }

theorem blockEntryCLM_apply (p q:Fiber) (B:SiteBlock) : blockEntryCLM p q B=B p q := rfl

theorem hsSq_contDiff : ContDiff ℝ ∞ hsSq := by
  unfold hsSq
  apply ContDiff.sum
  intro p _
  apply ContDiff.sum
  intro q _
  have hr : ContDiff ℝ ∞ (fun B:SiteBlock=>(B p q).re) :=
    Complex.reCLM.contDiff.comp (blockEntryCLM p q).contDiff
  have hi : ContDiff ℝ ∞ (fun B:SiteBlock=>(B p q).im) :=
    Complex.imCLM.contDiff.comp (blockEntryCLM p q).contDiff
  simp_rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

theorem radialFactor_contDiff (r2:ℝ) : ContDiff ℝ ∞ (radialFactor r2) := by
  unfold radialFactor
  have hh := hsSq_contDiff
  have h : ContDiff ℝ ∞ (fun B:SiteBlock=>(hsSq B-r2)/(3*r2)) := by fun_prop
  exact contDiff_const.sub ((Real.smoothTransition.contDiff (n:=⊤)).comp h)

theorem radialTrunc_contDiff (r2:ℝ) : ContDiff ℝ ∞ (radialTrunc r2) :=
  (radialFactor_contDiff r2).smul contDiff_id

#print axioms radialTrunc_eq
#print axioms radialTrunc_outer_zero
#print axioms radialTrunc_hsSq_le
#print axioms radialTrunc_hsNorm_le
#print axioms radialTrunc_star
#print axioms hsSq_contDiff
#print axioms radialTrunc_contDiff
end Step18Aux.LocalHeat.Radial
