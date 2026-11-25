-- SPDX-License-Identifier: Apache-2.0
import OctoberStripDerivatives
import OctoberCenteredQuadrature

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary YM.Stationary.Audience YM.Lattice YM.Bloch YM.Laurent YM.Exterior
open scoped Topology NNReal BigOperators ContDiff

/-- On the actual joint external/internal momentum variables the radian
    map (t,k) ↦ (t e₀,k) has operator norm at most one. -/
private def fourthTraceMap : (ℝ × Track) →L[ℝ] Phase (Album Axis) :=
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

private lemma fourthTraceMap_norm : ‖fourthTraceMap‖ ≤ 1 := by
  apply fourthTraceMap.opNorm_le_bound zero_le_one
  intro z
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  rintro (i|i)
  · change ‖((z.1 * step (0:Axis) i : ℝ):ℂ)‖ ≤ _
    by_cases hi : i = 0
    · simpa [hi,step_apply] using norm_fst_le z
    simp [step_apply,hi]
  · change ‖((z.2 i:ℝ):ℂ)‖ ≤ _
    simpa using (norm_le_pi_norm z.2 i).trans (norm_snd_le z)

/-- Quantitative fourth-order Cauchy estimate on the actual real momentum
    variables.  The four external and internal coordinates keep their original units. -/
theorem real_trace_fourth {F : Momentum → Momentum → ℂ} {σ C : ℝ}
    (h : Firm σ C (starTrack F)) (z : ℝ × Track) :
    ‖iteratedFDeriv ℝ 4 (fun x : ℝ × Track =>
       F (axes (x.1 • (step (0:Axis) : Track))) (axes x.2)) z‖ ≤ 1024*C/σ^4 := by
  have real (x : ℝ × Track) : star (fourthTraceMap x) = fourthTraceMap x := by
    funext i
    rcases i with i|i <;> simp [fourthTraceMap,axes]
  have H := toast_into h fourthTraceMap z (real z) 4
  have drop : C*circleTax σ 4 * ‖fourthTraceMap‖^4 ≤ C*circleTax σ 4 :=
    mul_le_of_le_one_right (mul_nonneg h.budget_nonneg (circleTax_pos h.width_pos 4).le)
      (pow_le_one₀ (norm_nonneg _) fourthTraceMap_norm)
  have tax : C * circleTax σ 4 = 1024*C/σ^4 := by
    norm_num [circleTax]
    ring
  exact H.trans (drop.trans_eq tax)

private lemma fourth_trace_smooth {F : Momentum → Momentum → ℂ} {σ C : ℝ}
    (h : Firm σ C (starTrack F)) :
    ContDiff ℝ ω (fun x : ℝ × Track => F (axes (x.1 • (step (0:Axis) : Track))) (axes x.2)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have real : star (fourthTraceMap x) = fourthTraceMap x := by
    funext i
    rcases i with i|i <;> simp [fourthTraceMap,axes]
  exact (((h.analytic (h.in_range real)).contDiffAt (n:=ω)).restrict_scalars ℝ).comp x fourthTraceMap.contDiff.contDiffAt

/-- Fourth external derivative at arbitrary real external and internal momenta. -/
theorem external_strip_fourth {F : Momentum → Momentum → ℂ} {σ C : ℝ}
    (h : Firm σ C (starTrack F)) (t : ℝ) (q : Track) :
    ‖iteratedDeriv 4 (fun s : ℝ => F (axes (s • (step (0:Axis) : Track))) (axes q)) t‖ ≤
        1024*C/σ^4 := by
  let W (x : ℝ × Track) := F (axes (x.1 • (step (0:Axis) : Track))) (axes x.2)
  let e : ℝ × Track := (1,0)
  let f (s : ℝ) := W (s,q)
  have hs : ContDiff ℝ ω W := fourth_trace_smooth h
  have ray := sipRay (u:=4) (t,q) e (hs.contDiffAt.analyticAt (x:=(t,q)))
  have shift : (fun s : ℝ => W ((t,q) + s • e)) = fun s => f (t+s) := by
    funext s
    simp [W,e,f]
  rw [shift] at ray
  change iteratedFDeriv ℝ 4 (fun s => f (t+s)) 0 (fun _ => 1) = _ at ray
  rw [← iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_comp_const_add] at ray
  simp only [add_zero] at ray
  change ‖iteratedDeriv 4 f t‖ ≤ _
  rw [ray]
  refine ((iteratedFDeriv ℝ 4 W (t,q)).le_opNorm _).trans ?_
  simpa [e,Prod.norm_def] using real_trace_fourth h (t,q)

/-- The same external bound after the physical real-part projection. -/
theorem external_strip_fourth_re {F : Momentum → Momentum → ℂ} {σ C : ℝ}
    (h : Firm σ C (starTrack F)) (t : ℝ) (q : Track) :
    |iteratedDeriv 4 (fun s : ℝ => (F (axes (s • (step (0:Axis) : Track))) (axes q)).re) t| ≤
        1024*C/σ^4 := by
  let f (s : ℝ) := F (axes (s • (step (0:Axis) : Track))) (axes q)
  have hs : ContDiff ℝ ω f := (fourth_trace_smooth h).comp (contDiff_id.prodMk contDiff_const)
  have id : iteratedDeriv 4 (Complex.reCLM ∘ f) t = (iteratedDeriv 4 f t).re := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [Complex.reCLM.iteratedFDeriv_comp_left hs.contDiffAt le_top]
    rfl
  change |iteratedDeriv 4 (Complex.reCLM ∘ f) t| ≤ _
  rw [id]
  exact (Complex.abs_re_le_norm _).trans (external_strip_fourth h t q)

private theorem symmetric_remainder {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E → V} (diff : Differentiable ℝ g)
    {K : ℝ} (pos : 0 ≤ K)
    (lip : ∀ z x, ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ K*‖z-x‖) (x v : E) :
    ‖(g (x+v)-g x)+(g (x-v)-g x)‖ ≤ 2*K*‖v‖^2 := by
  have rest (y : E) : ‖g (x+y) - g x - fderiv ℝ g x y‖ ≤ K*‖y‖^2 := by
    have slope (z : E) (hz : z ∈ Metric.closedBall x ‖y‖) :
        ‖fderiv ℝ g z-fderiv ℝ g x‖ ≤ K*‖y‖ :=
      (lip z x).trans (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz) pos)
    have value := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun z _ => diff z) slope
      (convex_closedBall x ‖y‖) (Metric.mem_closedBall_self (norm_nonneg _))
      (show x+y ∈ Metric.closedBall x ‖y‖ by simp [Metric.mem_closedBall,dist_eq_norm])
    simpa only [add_sub_cancel_left,pow_two,mul_assoc] using value
  have rhs := (norm_add_le (g (x+v)-g x-fderiv ℝ g x v)
    (g (x+(-v))-g x-fderiv ℝ g x (-v))).trans (add_le_add (rest v) (rest (-v)))
  rw [map_neg,norm_neg,← sub_eq_add_neg] at rhs
  calc
    _ = ‖(g (x+v)-g x-fderiv ℝ g x v)+(g (x-v)-g x- -(fderiv ℝ g x v))‖ := by congr 1; abel
    _ ≤ _ := rhs.trans_eq (by ring)

/-- Centered second-difference bound for the half external second derivative
    in the internal momentum on its real cover. -/
theorem transverse_strip_central {F : Momentum → Momentum → ℂ} {σ C : ℝ}
    (h : Firm σ C (starTrack F)) (x y : Track) :
    ‖strolls F (x+y)+strolls F (x-y)-2*strolls F x‖ ≤ (1024*C/σ^4)*‖y‖^2 := by
  let W (x : ℝ × Track) := F (axes (x.1 • (step (0:Axis) : Track))) (axes x.2)
  let B := iteratedFDeriv ℝ 2 W
  let e : ℝ × Track := (1,0)
  let K := 1024*C/σ^4
  have en : ‖e‖ = 1 := by simp [e,Prod.norm_def]
  have hs : ContDiff ℝ ω W := fourth_trace_smooth h
  have hσ := h.width_pos
  have hc := h.budget_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have L : LipschitzWith (Real.toNNReal K) (iteratedFDeriv ℝ 3 W) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hs.differentiable_iteratedFDeriv (m:=3) (WithTop.coe_lt_top _))
    intro z
    change ‖fderiv ℝ (iteratedFDeriv ℝ 3 W) z‖ ≤ (Real.toNNReal K:ℝ)
    rw [fare_lefter,Real.coe_toNNReal _ hK]
    exact real_trace_fourth h z
  have lip (z w : ℝ × Track) : ‖fderiv ℝ B z-fderiv ℝ B w‖ ≤ K*‖z-w‖ := by
    have b := lipschitzWith_iff_norm_sub_le.mp L z w
    rw [Real.coe_toNNReal _ hK] at b
    let E := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => ℝ × Track) ℂ).symm
    change ‖E (fderiv ℝ B z)-E (fderiv ℝ B w)‖ ≤ _ at b
    rw [← dist_eq_norm,E.isometry.dist_eq,dist_eq_norm] at b
    exact b
  have ray (q : Track) : strolls F q = (1/2:ℂ) * B (0,q) (fun _ => e) := by
    rw [strolls,show B (0,q) (fun _ => e) = _ from (sipRay (u:=2) (0,q) e (hs.contDiffAt.analyticAt)).symm]
    congr 2
    funext t
    simp [W,e]
  let T := (B (0,x+y)-B (0,x))+(B (0,x-y)-B (0,x))
  have cost : ‖T‖ ≤ 2*K*‖y‖^2 := by
    have b := symmetric_remainder (hs.differentiable_iteratedFDeriv (m:=2) (WithTop.coe_lt_top _)) hK lip (0,x) (0,y)
    simpa only [T,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero,Prod.norm_def,norm_zero,
      max_eq_right (norm_nonneg _)] using b
  have eval := T.le_opNorm (fun _ => e)
  simp only [en,Finset.prod_const_one,mul_one] at eval
  have equal : strolls F (x+y)+strolls F (x-y)-2*strolls F x = (1/2:ℂ)*T (fun _ => e) := by
    simp only [ray,T,_root_.add_apply,_root_.sub_apply]; ring
  rw [equal,norm_mul]
  refine (mul_le_mul_of_nonneg_left (eval.trans cost) (norm_nonneg _)).trans_eq ?_
  norm_num
  dsimp only [K]; ring

/-- The internal centered cells read the original half external derivative. -/
theorem transverse_second_grid_to_alpha {G : Gauge} {F : Award G} {σ C : ℝ}
    (b : G.ColorIndex) (firm : ∀ i j, Firm σ C (starTrack (F i j))) (n : Side) :
    |(shop n (fun q => (1/2:ℂ) * flareY 2 (fun t =>
      F (coord 1,b) (coord 1,b) (axes (t • (step (0:Axis) : Track))) q))).re -
        alphaPay b (profitable F)| ≤ (512*C/σ^4)*(Real.pi/n.val)^2 := by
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
  have hc := hk.budget_nonneg
  have hσ := hk.width_pos
  have hg := centered_momentum_quadrature n Q (1024*C/σ^4) (by positivity) periodic
    (transverse_strip_lipschitz hk).continuous (transverse_strip_central hk)
  change |(shop n Q).re - _| ≤ _
  rw [← transverse_stock_eq_alpha b firm,← Complex.sub_re]
  refine ((Complex.abs_re_le_norm _).trans hg).trans_eq ?_
  ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.real_trace_fourth
#print axioms OctoberRecovery.Stationary.external_strip_fourth_re
#print axioms OctoberRecovery.Stationary.transverse_strip_central
#print axioms OctoberRecovery.Stationary.transverse_second_grid_to_alpha
