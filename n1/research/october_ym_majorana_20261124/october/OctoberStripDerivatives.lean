-- SPDX-License-Identifier: Apache-2.0
import OctoberTransverseQuadrature

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary YM.Stationary.Audience YM.Lattice YM.Bloch YM.Laurent YM.Exterior
open scoped Topology NNReal BigOperators ContDiff

/-- On the actual joint external/internal momentum variables the radian
    map (t,k) ↦ (t e₀,k) has operator norm at most one. -/
private def realTraceMap : (ℝ × Track) →L[ℝ] Phase (Album Axis) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => Sum.elim (axes (z.1 • (step (0:Axis) : Track))) (axes z.2)
    map_add' := by
      intro x y
      funext i
      rcases i with i|i
      · by_cases hi : i = 0 <;> simp [axes,hi]
      · simp [axes]
    map_smul' := by
      intro a x
      funext i
      rcases i with i|i
      · by_cases hi : i = 0 <;> simp [axes,hi,Complex.real_smul]
      · simp [axes,Complex.real_smul] }

private lemma realTraceMap_norm : ‖realTraceMap‖ ≤ 1 := by
  apply realTraceMap.opNorm_le_bound zero_le_one
  intro z
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  rintro (i|i)
  · change ‖((z.1 * step (0:Axis) i : ℝ):ℂ)‖ ≤ _
    by_cases hi : i = 0
    · simpa [hi,step_apply] using norm_fst_le z
    simp [step_apply,hi]
  · change ‖((z.2 i:ℝ):ℂ)‖ ≤ _
    simpa using (norm_le_pi_norm z.2 i).trans (norm_snd_le z)

/-- Quantitative third-order Cauchy estimate on the actual real momentum
    variables.  The four external and internal coordinates keep their original units. -/
theorem real_trace_third {F : Momentum → Momentum → ℂ} {σ C : ℝ}
    (h : Firm σ C (starTrack F)) (z : ℝ × Track) :
    ‖iteratedFDeriv ℝ 3 (fun x : ℝ × Track =>
       F (axes (x.1 • (step (0:Axis) : Track))) (axes x.2)) z‖ ≤ 64*C/σ^3 := by
  have real (x : ℝ × Track) : star (realTraceMap x) = realTraceMap x := by
    funext i
    rcases i with i|i <;> simp [realTraceMap,axes]
  have H := toast_into h realTraceMap z (real z) 3
  have drop : C*circleTax σ 3 * ‖realTraceMap‖^3 ≤ C*circleTax σ 3 :=
    mul_le_of_le_one_right (mul_nonneg h.budget_nonneg (circleTax_pos h.width_pos 3).le)
      (pow_le_one₀ (norm_nonneg _) realTraceMap_norm)
  have tax : C * circleTax σ 3 = 64*C/σ^3 := by
    norm_num [circleTax]
    ring
  exact H.trans (drop.trans_eq tax)

private lemma real_trace_smooth {F : Momentum → Momentum → ℂ} {σ C : ℝ}
    (h : Firm σ C (starTrack F)) :
    ContDiff ℝ ω (fun x : ℝ × Track => F (axes (x.1 • (step (0:Axis) : Track))) (axes x.2)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have real : star (realTraceMap x) = realTraceMap x := by
    funext i
    rcases i with i|i <;> simp [realTraceMap,axes]
  exact (((h.analytic (h.in_range real)).contDiffAt (n:=ω)).restrict_scalars ℝ).comp x realTraceMap.contDiff.contDiffAt

/-- The internal Lipschitz constant of the half external second derivative
    is at most 32 C / σ³ for the supplied joint strip. -/
theorem transverse_strip_lipschitz {F : Momentum → Momentum → ℂ} {σ C : ℝ}
    (h : Firm σ C (starTrack F)) :
    LipschitzWith (Real.toNNReal (32*C/σ^3)) (strolls F) := by
  let W (x : ℝ × Track) := F (axes (x.1 • (step (0:Axis) : Track))) (axes x.2)
  let B := iteratedFDeriv ℝ 2 W
  let e : ℝ × Track := (1,0)
  have en : ‖e‖ = 1 := by simp [e,Prod.norm_def]
  have hs : ContDiff ℝ ω W := real_trace_smooth h
  have hc := h.budget_nonneg
  have hσ := h.width_pos
  have hl : LipschitzWith (Real.toNNReal (64*C/σ^3)) B := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hs.differentiable_iteratedFDeriv (m:=2) (by exact WithTop.coe_lt_top _))
    intro x
    change ‖fderiv ℝ (iteratedFDeriv ℝ 2 W) x‖ ≤ (Real.toNNReal (64*C/σ^3):ℝ)
    rw [fare_lefter,Real.coe_toNNReal _ (by positivity)]
    exact real_trace_third h x
  have ray (q : Track) : strolls F q = (1/2:ℂ) * B (0,q) (fun _ => e) := by
    rw [strolls,show B (0,q) (fun _ => e) = _ from (sipRay (u:=2) (0,q) e (hs.contDiffAt.analyticAt)).symm]
    congr 2
    funext t
    simp [W,e]
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro p q
  rw [ray,ray,← mul_sub,← _root_.sub_apply,norm_mul]
  have eval := (B (0,p) - B (0,q)).le_opNorm (fun _ => e)
  simp only [en,Finset.prod_const_one,mul_one] at eval
  have bound := lipschitzWith_iff_norm_sub_le.mp hl (0,p) (0,q)
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    Real.coe_toNNReal _ (by positivity : 0 ≤ 64*C/σ^3)] at bound
  refine (mul_le_mul_of_nonneg_left (eval.trans bound) (norm_nonneg _)).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num
  ring

/-- Third external derivative at arbitrary real external and internal momenta. -/
theorem external_strip_third {F : Momentum → Momentum → ℂ} {σ C : ℝ}
    (h : Firm σ C (starTrack F)) (t : ℝ) (q : Track) :
    ‖iteratedDeriv 3 (fun s : ℝ => F (axes (s • (step (0:Axis) : Track))) (axes q)) t‖ ≤
        64*C/σ^3 := by
  let W (x : ℝ × Track) := F (axes (x.1 • (step (0:Axis) : Track))) (axes x.2)
  let e : ℝ × Track := (1,0)
  let f (s : ℝ) := W (s,q)
  have hs : ContDiff ℝ ω W := real_trace_smooth h
  have ray := sipRay (u:=3) (t,q) e (hs.contDiffAt.analyticAt (x:=(t,q)))
  have shift : (fun s : ℝ => W ((t,q) + s • e)) = fun s => f (t+s) := by
    funext s
    simp [W,e,f]
  rw [shift] at ray
  change iteratedFDeriv ℝ 3 (fun s => f (t+s)) 0 (fun _ => 1) = _ at ray
  rw [← iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_comp_const_add] at ray
  simp only [add_zero] at ray
  change ‖iteratedDeriv 3 f t‖ ≤ _
  rw [ray]
  refine ((iteratedFDeriv ℝ 3 W (t,q)).le_opNorm _).trans ?_
  simpa [e,Prod.norm_def] using real_trace_third h (t,q)

/-- The same external bound after the physical real-part projection. -/
theorem external_strip_third_re {F : Momentum → Momentum → ℂ} {σ C : ℝ}
    (h : Firm σ C (starTrack F)) (t : ℝ) (q : Track) :
    |iteratedDeriv 3 (fun s : ℝ => (F (axes (s • (step (0:Axis) : Track))) (axes q)).re) t| ≤
        64*C/σ^3 := by
  let f (s : ℝ) := F (axes (s • (step (0:Axis) : Track))) (axes q)
  have hs : ContDiff ℝ ω f := (real_trace_smooth h).comp (contDiff_id.prodMk contDiff_const)
  have id : iteratedDeriv 3 (Complex.reCLM ∘ f) t = (iteratedDeriv 3 f t).re := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [Complex.reCLM.iteratedFDeriv_comp_left hs.contDiffAt le_top]
    rfl
  change |iteratedDeriv 3 (Complex.reCLM ∘ f) t| ≤ _
  rw [id]
  exact (Complex.abs_re_le_norm _).trans (external_strip_third h t q)

/-- Exact finite-torus comparison to the published coefficient using the
    original joint-strip width and height, including the Taylor factor. -/
theorem transverse_strip_grid_to_alpha {G : Gauge} {F : Award G} {σ C : ℝ}
    (b : G.ColorIndex) (firm : ∀ i j, Firm σ C (starTrack (F i j))) (n : Side) :
    |(shop n (fun q => (1/2:ℂ) * flareY 2 (fun t =>
      F (coord 1,b) (coord 1,b) (axes (t • (step (0:Axis) : Track))) q))).re -
        alphaPay b (profitable F)| ≤ (32*C/σ^3)*Real.pi/n.val := by
  let k : Fslot G := (coord 1,b)
  let A := F k k
  let Q (q : Momentum) := (1/2:ℂ)*flareY 2 (fun t => A (axes (t • (step (0:Axis) : Track))) q)
  have hk := firm k k
  have periodic (x : Corn Axis) (z : Cover) : Q (walk Axis x + reciprocal z) = Q (walk Axis x) := by
    unfold Q
    congr 2
    funext t
    have ht := stock_take A hk (Work.F07.realStrip _ hk.width_pos (axes_real (t • (step (0:Axis) : Track))))
    apply ht.1.reset
    intro i
    simpa [walk] using ht.width_pos
  have hg := momentum_quadrature n Q (Real.toNNReal (32*C/σ^3)) periodic (transverse_strip_lipschitz hk)
  have hc := hk.budget_nonneg
  have hσ := hk.width_pos
  rw [Real.coe_toNNReal _ (by positivity)] at hg
  change |(shop n Q).re - _| ≤ _
  rw [← transverse_stock_eq_alpha b firm,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hg

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.real_trace_third
#print axioms OctoberRecovery.Stationary.transverse_strip_lipschitz
#print axioms OctoberRecovery.Stationary.external_strip_third
#print axioms OctoberRecovery.Stationary.external_strip_third_re
#print axioms OctoberRecovery.Stationary.transverse_strip_grid_to_alpha
