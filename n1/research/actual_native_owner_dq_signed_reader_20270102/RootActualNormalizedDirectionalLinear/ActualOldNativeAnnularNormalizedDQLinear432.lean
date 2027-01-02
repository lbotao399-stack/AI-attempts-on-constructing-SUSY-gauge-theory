import ActualOldCompactNormalizedDQBound432
import ActualOldNativeAnnularFixedLocalLipschitz432
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ContDiff Topology
open Set
noncomputable section
variable {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A][FiniteDimensional ℝ A]
/-- The original normalized right-trivial directional color formula
is genuinely C¹ on the nonzero mean domain as a function of both its
base and tangent. Its existing continuity-only proof is upgraded using
the same entrywise analytic normalization and derivative, not a new Q. -/
theorem actualOldNativeNormalizedMeanDirColorC1432(Q:A→Mat2)
    (hQ:∀i j,ContDiff ℝ ⊤ (fun x=>Q x i j))(x v:A)(c:Fin 3)(hn:Q x≠0):
    ContDiffAt ℝ 1 (fun xv:A×A=>actualOldNormalizedMeanDirectionalColor432 Q xv.1 xv.2 c) (x,v):=by
  have hs:∀i j,ContDiffAt ℝ ⊤ (fun y=>actualFirstProtectedNormalizedMean432 (Q y) i j) x:=
    fun i j=>rawTopActualNormalizedMeanAtEntrySmooth432 x Q (fun i j=>(hQ i j).contDiffAt) hn i j
  have hD:∀i j,ContDiffAt ℝ 1 (fun xv:A×A=>actualOldNormalizedMeanDirectionalMatrix432 Q xv.1 xv.2 i j) (x,v):=by
    intro i j
    have hd:ContDiffAt ℝ 1 (fun y=>fderiv ℝ (fun z=>actualFirstProtectedNormalizedMean432 (Q z) i j) y) x:=
      (hs i j).fderiv_right (by simp)
    exact (hd.comp (x,v) contDiffAt_fst).clm_apply contDiffAt_snd
  have hN:∀i j,ContDiffAt ℝ 1 (fun xv:A×A=>actualFirstProtectedNormalizedMean432 (Q xv.1) i j) (x,v):=by
    intro i j
    exact ((hs i j).of_le (by simp)).comp (x,v) contDiffAt_fst
  let B:A×A→Mat2:=fun xv=>actualOldNormalizedMeanDirectionalMatrix432 Q xv.1 xv.2 *
    star (actualFirstProtectedNormalizedMean432 (Q xv.1))
  have hB:∀i j,ContDiffAt ℝ 1 (fun xv=>B xv i j) (x,v):=by
    intro i j
    simp only [B,Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two]
    exact ((hD i 0).mul (Complex.conjCLE.contDiff.contDiffAt.comp (x,v) (hN j 0))).add
      ((hD i 1).mul (Complex.conjCLE.contDiff.contDiffAt.comp (x,v) (hN j 1)))
  have h0:=fun xv=> (colorCoeff_formula (B xv)).1
  have h1:=fun xv=> (colorCoeff_formula (B xv)).2.1
  have h2:=fun xv=> (colorCoeff_formula (B xv)).2.2
  change ContDiffAt ℝ 1 (fun xv=>colorCoeff (B xv) c) (x,v)
  have hc:c=0∨c=1∨c=2:=by omega
  rcases hc with hc|hc|hc
  · rw [hc]
    simp_rw [h0]
    exact ((Complex.imCLM.contDiff.contDiffAt.comp (x,v) (hB 0 1)).add
      (Complex.imCLM.contDiff.contDiffAt.comp (x,v) (hB 1 0))).div_const 2
  · rw [hc]
    simp_rw [h1]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp (x,v) (hB 0 1)).sub
      (Complex.reCLM.contDiff.contDiffAt.comp (x,v) (hB 1 0))).div_const 2
  · rw [hc]
    simp_rw [h2]
    exact ((Complex.imCLM.contDiff.contDiffAt.comp (x,v) (hB 0 0)).sub
      (Complex.imCLM.contDiff.contDiffAt.comp (x,v) (hB 1 1))).div_const 2

/-- Uniform actual linear comparison on one fixed finite connector
family of bounded tangents. The derivative is bounded on the compact
nonzero-mean ball times the bounded tangent ball, then convex
mean-value; no modulus of uniform continuity is treated as linear. -/
theorem actualOldNativeNormalizedMeanDirColorLinearRadius432(Q:A→Mat2)
    (hQ:∀i j,ContDiff ℝ ⊤ (fun x=>Q x i j))(x0:A)(hn:Q x0≠0)
    (B:ℝ)(hB:0≤B)(c:Fin 3):
    ∃r C:ℝ,0<r∧0≤C∧∀x v v0:A,‖x-x0‖≤r→‖v‖≤B→‖v0‖≤B→
      |actualOldNormalizedMeanDirectionalColor432 Q x v c-
        actualOldNormalizedMeanDirectionalColor432 Q x0 v0 c|≤C*max ‖x-x0‖ ‖v-v0‖:=by
  have hc:Continuous Q:=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (hQ i j).continuous
  have ho:IsOpen {x:A|Q x≠0}:=hc.isOpen_preimage _ isOpen_ne
  obtain ⟨R,hR,hRin⟩:=Metric.isOpen_iff.mp ho x0 hn
  let K:=Metric.closedBall x0 (R/2)
  let V:=Metric.closedBall (0:A) B
  have hnK:∀x∈K,Q x≠0:=by
    intro x hx
    apply hRin
    exact (show dist x x0≤R/2 from hx).trans_lt (by linarith)
  let f:=fun xv:A×A=>actualOldNormalizedMeanDirectionalColor432 Q xv.1 xv.2 c
  have hs:∀p∈K×ˢV,ContDiffAt ℝ 1 f p:=fun p hp=>
    actualOldNativeNormalizedMeanDirColorC1432 Q hQ p.1 p.2 c (hnK _ hp.1)
  have hcont:ContinuousOn (fun p=>‖fderiv ℝ f p‖) (K×ˢV):=by
    intro p hp
    exact ((hs p hp).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  have hk:IsCompact (K×ˢV):=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩:BddAbove ((fun p=>‖fderiv ℝ f p‖) '' (K×ˢV)):=hk.bddAbove_image hcont
  have hcv:Convex ℝ (K×ˢV):=(convex_closedBall _ _).prod (convex_closedBall _ _)
  refine ⟨R/2,max C 0,by positivity,le_max_right _ _,?_⟩
  intro x v v0 hx hv hv0
  have hxK:x∈K:=by simpa [K,Metric.mem_closedBall,dist_eq_norm] using hx
  have h0K:x0∈K:=Metric.mem_closedBall_self (by positivity)
  have hvV:v∈V:=by simpa [V,Metric.mem_closedBall,dist_zero_right] using hv
  have hv0V:v0∈V:=by simpa [V,Metric.mem_closedBall,dist_zero_right] using hv0
  have hh:=Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (C:=max C (0:ℝ)) (f:=f)
    (f':=fun p=>fderiv ℝ f p) (fun p hp=>((hs p hp).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    (fun p hp=>(hC ⟨p,hp,rfl⟩).trans (le_max_left C (0:ℝ))) hcv
    (show (x0,v0)∈K×ˢV from ⟨h0K,hv0V⟩) (show (x,v)∈K×ˢV from ⟨hxK,hvV⟩)
  simpa [f,Real.norm_eq_abs,Prod.sub_def,Prod.norm_def] using hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeNormalizedMeanDirColorC1432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeNormalizedMeanDirColorLinearRadius432
