import XuGap.ActualOriginalCenterTimeEqMap
import XuGap.ActualPointFormFromWeightedRead
import XuGap.ActualPhysicalPointUniformWeighted
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (F:PointForm S.resolution.pieces) (Fn:ℕ→PointForm S.resolution.pieces)
 {C δ:ℝ} {d:ℕ} (hC:0≤C) (hδ:0<δ)
 (W:ℝ→Momentum→S.resolution.smooth→S.resolution.smooth→ℂ)
 (hBound:∀ t:ℝ,0≤t→∀ x u v,‖W t x u v‖≤C*Real.exp (-δ*t)*S.resolution.pieces.p d u*S.resolution.pieces.p d v)
 (hTail:∀ n:ℕ,∀ x u v,(Fn n).read x u v-F.read x u v=
    -(∫ t in Ioi (n:ℝ),W t x u v))
def actualWilsonTailCost (n:ℕ):ℝ:=C/δ*Real.exp (-δ*n)
include hC hδ hBound hTail in
omit [CompleteSpace H] in
theorem actualWilsonTail_weighted (n:ℕ) (x:Momentum) (u v:S.resolution.smooth):
    ‖(Fn n).read x u v-F.read x u v‖≤actualWilsonTailCost (C:=C) (δ:=δ) n*
      S.resolution.pieces.p d u*S.resolution.pieces.p d v:=by
  rw [hTail,norm_neg]
  let B:=C*S.resolution.pieces.p d u*S.resolution.pieces.p d v
  have hB:0≤B:=by unfold B;positivity
  have hi:IntegrableOn (fun t:ℝ=>B*Real.exp (-δ*t)) (Ioi (n:ℝ)) volume:=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) (n:ℝ)).const_mul B
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h:=hBound t (le_trans (Nat.cast_nonneg _) ht.le) x u v
    calc
      ‖W t x u v‖≤_:=h
      _=B*Real.exp (-δ*t):=by unfold B;ring
  · rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hδ)]
    unfold B actualWilsonTailCost
    field_simp
    ring
include hC hδ in
theorem actualWilsonTailCost_nonneg (n:ℕ):0≤actualWilsonTailCost (C:=C) (δ:=δ) n:=by unfold actualWilsonTailCost;positivity
include hδ in
theorem actualWilsonTailCost_tendsto:Tendsto (actualWilsonTailCost (C:=C) (δ:=δ)) atTop (𝓝 0):=by
  unfold actualWilsonTailCost
  have ht:Tendsto (fun n:ℕ=>-δ*(n:ℝ)) atTop atBot:=
    ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hδ)).mpr tendsto_id).comp tendsto_natCast_atTop_atTop
  simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul (C/δ)
include hC hδ hBound hTail in
def actualWilsonTailPointForm (n:ℕ):PointForm S.resolution.pieces:=
  actualPointForm_fromWeightedRead S (fun x=>(Fn n).read x-F.read x)
    (fun u v=>by simpa using ((Fn n).continuous u v).sub (F.continuous u v))
    (actualWilsonTailCost_nonneg hC hδ n)
    (actualWilsonTail_weighted S F Fn hC hδ W hBound hTail n)
#print axioms XuGap.actualWilsonTailCost
#print axioms XuGap.actualWilsonTail_weighted
#print axioms XuGap.actualWilsonTailCost_nonneg
#print axioms XuGap.actualWilsonTailCost_tendsto
#print axioms XuGap.actualWilsonTailPointForm
end XuGap
