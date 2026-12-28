import XuGap.ActualWilsonCorrected
import XuGap.ActualPointRemainderUniformGraph
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (F:PointForm S.resolution.pieces) (Fn:ℕ→PointForm S.resolution.pieces)
 (L:Momentum→S.resolution.smooth→S.resolution.smooth→WilsonWord ℂ)
 (fp:FinitePart) (t₀:ℝ) (ht₀:0≤t₀)
 (hFn:∀ n:ℕ,∀ x u v,(Fn n).read x u v=actualWilsonCorrected (L x u v) fp (t₀+n))
 (hF:∀ x u v,F.read x u v=(L x u v).integrated fp)
 {C δ:ℝ} {d:ℕ} (hC:0≤C) (hδ:0<δ)
 (hBound:∀ t:ℝ,t₀≤t→∀ x u v,‖(L x u v).R t‖≤C*Real.exp (-δ*t)*S.resolution.pieces.p d u*S.resolution.pieces.p d v)
def actualWilsonTailStartCost (n:ℕ):ℝ:=C/δ*Real.exp (-δ*(t₀+n))
include ht₀ hFn hF hC hδ hBound in
omit [CompleteSpace H] hC in
theorem actualWilsonTailStart_weighted (n:ℕ) (x:Momentum) (u v:S.resolution.smooth):
    ‖(Fn n).read x u v-F.read x u v‖≤actualWilsonTailStartCost t₀ (C:=C) (δ:=δ) n*
      S.resolution.pieces.p d u*S.resolution.pieces.p d v:=by
  rw [hFn,hF,actualWilsonCorrected_tail (L x u v) fp (by positivity:0≤t₀+(n:ℝ)),norm_neg]
  let B:=C*S.resolution.pieces.p d u*S.resolution.pieces.p d v
  have hi:IntegrableOn (fun t:ℝ=>B*Real.exp (-δ*t)) (Ioi (t₀+(n:ℝ))) volume:=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) _).const_mul B
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h:=hBound t (le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) n]) ht.le) x u v
    convert h using 1
    unfold B
    ring
  · rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hδ)]
    unfold B actualWilsonTailStartCost
    field_simp
    ring
include hC hδ in
theorem actualWilsonTailStart_nonneg (n:ℕ):0≤actualWilsonTailStartCost t₀ (C:=C) (δ:=δ) n:=by unfold actualWilsonTailStartCost;positivity
include ht₀ hC hδ in
theorem actualWilsonTailStart_max (n:ℕ):actualWilsonTailStartCost t₀ (C:=C) (δ:=δ) n≤C/δ:=by
  unfold actualWilsonTailStartCost
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (by positivity))
include hδ in
theorem actualWilsonTailStart_tendsto:
    Tendsto (actualWilsonTailStartCost t₀ (C:=C) (δ:=δ)) atTop (𝓝 0):=by
  have ht:Tendsto (fun n:ℕ=>-δ*(n:ℝ)) atTop atBot:=
    ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hδ)).mpr tendsto_id).comp tendsto_natCast_atTop_atTop
  have h:=((Real.tendsto_exp_atBot.comp ht).const_mul (C/δ*Real.exp (-δ*t₀)))
  unfold actualWilsonTailStartCost
  simp only [mul_zero] at h
  convert h using 1
  funext n
  rw [show -δ*(t₀+(n:ℝ))=-δ*t₀+-δ*n by ring,Real.exp_add]
  simp only [Function.comp_apply]
  ring
#print axioms XuGap.actualWilsonTailStart_weighted
#print axioms XuGap.actualWilsonTailStart_nonneg
#print axioms XuGap.actualWilsonTailStart_max
#print axioms XuGap.actualWilsonTailStart_tendsto
end XuGap
