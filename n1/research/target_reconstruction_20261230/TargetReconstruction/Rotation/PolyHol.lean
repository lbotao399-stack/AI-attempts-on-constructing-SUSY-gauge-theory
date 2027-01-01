import TargetReconstruction.Rotation.PolyBound

/-! # Continuation of the spectral integral along a meridian -/

namespace TargetReconstruction.Rotation.Poly
open MeasureTheory Complex Filter Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

open Set

def Spec (f : Space → ℂ) (m : Measure Space) := m (ConeAt 3)ᶜ = 0 ∧
  ∀ x : Space, 1/2 ≤ x 3 → f x = ∫ q, weight 3 (x 3 - 1/2) x q ∂m

def On (f : Space → ℂ) (r : ℝ) (p : MP) :=
  ∀ x : Space, ‖x‖ = 1 → f (r • x) = at' p fun i => x i

def kernel (r η : ℝ) (e : Dir) (q : Space) :=
  Real.exp (-(r*Real.cosh η - 1/2)*q 3 - r*Real.sinh η*⟪e,sp q⟫_ℝ)

lemma sp_cont : Continuous sp := by unfold sp; fun_prop

lemma cone {q : Space} (hq : q ∈ ConeAt 3) : ‖sp q‖ ≤ q 3 := by
  obtain ⟨h1,h2⟩ := hq
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), norm_sum] at h2
  nlinarith [norm_sp q]

private def F (r : ℝ) (e : Dir) (z : ℂ) (q : Space) :=
  cexp (-(r*cosh z - 1/2)*(q 3) - r*sinh z*⟪e,sp q⟫_ℝ)

private def U (r : ℝ) := {z : ℂ | |r*(sinh z).re| < r*(cosh z).re - 1/2}

private lemma U_open (r : ℝ) : IsOpen (U r) := isOpen_lt (by fun_prop) (by fun_prop)

lemma margin {r η : ℝ} (h : Real.exp η ≤ r) :
    1 ≤ r*Real.cosh η - r*Real.sinh η := by
  rw [← mul_sub,Real.cosh_sub_sinh,Real.exp_neg,← div_eq_mul_inv]
  exact (one_le_div (Real.exp_pos _)).mpr h

private lemma mem_U {r η : ℝ} (hη : 0 ≤ η) (h : Real.exp η ≤ r) : (η : ℂ) ∈ U r := by
  have hr := (Real.exp_pos _).trans_le h
  simp only [U, mem_setOf_eq, ← ofReal_sinh, ← ofReal_cosh, ofReal_re,
    abs_of_nonneg (mul_nonneg hr.le (Real.sinh_nonneg_iff.mpr hη))]
  linarith [margin h]

private lemma F_bound {r : ℝ} {e : Dir} (he : ‖e‖ = 1) {q : Space} (hq : q ∈ ConeAt 3)
    {z : ℂ} (hz : z ∈ U r) : ‖F r e z q‖ ≤ 1 := by
  have h : |⟪e,sp q⟫_ℝ| ≤ q 3 := (abs_real_inner_le_norm e (sp q)).trans (by rw [he,one_mul]; exact cone hq)
  have a := mul_le_mul (le_of_lt (show |r*(sinh z).re| < r*(cosh z).re - 1/2 from hz))
    h (abs_nonneg _) ((abs_nonneg _).trans hz.le)
  rw [← abs_mul] at a
  rw [F, norm_exp, Real.exp_le_one_iff]
  norm_num [mul_re]
  linarith [(abs_le.mp a).1]

lemma kernel_le {r η : ℝ} (hη : 0 ≤ η) (h : Real.exp η ≤ r) {e : Dir} (he : ‖e‖ = 1)
    {q : Space} (hq : q ∈ ConeAt 3) : kernel r η e q ≤ 1 := by
  have a := F_bound he hq (mem_U hη h)
  rw [F, norm_exp, ← ofReal_sinh, ← ofReal_cosh] at a
  simpa [kernel, mul_re, -ofReal_sinh, -ofReal_cosh] using a

private def F' (r : ℝ) (e : Dir) (z : ℂ) (q : Space) :=
  F r e z q * (-(r*sinh z - 0)*(q 3) - r*cosh z*⟪e,sp q⟫_ℝ)

private lemma der (r : ℝ) (e : Dir) (z : ℂ) (q : Space) :
    HasDerivAt (fun w => F r e w q) (F' r e z q) z := by
  unfold F' F
  exact (((((hasDerivAt_cosh z).const_mul (r:ℂ)).sub (hasDerivAt_const z (1/2:ℂ))).neg.mul_const
    (q 3 : ℂ)).sub (((hasDerivAt_sinh z).const_mul (r:ℂ)).mul_const (⟪e,sp q⟫_ℝ:ℂ))).cexp

private lemma hol {m : Measure Space} [IsFiniteMeasure m] (hm : m (ConeAt 3)ᶜ = 0)
    {e : Dir} (he : ‖e‖ = 1) (r : ℝ) :
    AnalyticOnNhd ℂ (fun z => ∫ q, F r e z q ∂m) (U r) := by
  apply (analyticOnNhd_iff_differentiableOn (U_open r)).mpr
  intro z hz
  obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp (U_open r) z hz
  have h0 : 0 < δ/2 := by positivity
  have ae : ∀ᵐ q ∂m, q ∈ ConeAt 3 := ae_iff.mpr hm
  have meas (w : ℂ) : AEStronglyMeasurable (F r e w) m :=
    (show Continuous (F r e w) by unfold F; have := sp_cont; fun_prop).aestronglyMeasurable
  have meas' : AEStronglyMeasurable (F' r e z) m :=
    (show Continuous (F' r e z) by unfold F' F; have := sp_cont; fun_prop).aestronglyMeasurable
  have int : Integrable (F r e z) m := (integrable_const (1:ℝ)).mono' (meas _)
    (ae.mono fun _ hq => F_bound he hq hz)
  have bd : ∀ᵐ q ∂m, ∀ w ∈ Metric.ball z (δ/2), ‖F' r e w q‖ ≤ 1 / (δ/2) := by
    refine ae.mono fun q hq w hw => ?_
    rw [← (der r e w q).deriv]
    apply norm_deriv_le_of_forall_mem_sphere_norm_le h0
    · exact (show Differentiable ℂ (fun y => F r e y q) from fun y =>
        (der r e y q).differentiableAt).diffContOnCl
    intro y hy
    apply F_bound he hq (hδ _)
    rw [Metric.mem_ball]
    have := dist_triangle y w z
    rw [Metric.mem_sphere] at hy
    rw [Metric.mem_ball] at hw
    linarith
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=m) (F:=F r e) (F':=F' r e)
    (x₀:=z) (bound:=fun _ => 1 / (δ/2)) (Metric.ball_mem_nhds z h0)
    (Eventually.of_forall meas) int meas' bd (integrable_const _) (Eventually.of_forall fun q w _ => der r e w q)
  exact d.2.differentiableAt.differentiableWithinAt

private def path (e : Dir) (z : ℂ) := pt (I*sinh z) (cosh z) e

private lemma path_diff (p : MP) (e : Dir) : Differentiable ℂ (fun z => at' p (path e z)) := by
  unfold at'
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply hp.mul
    cases i using Fin.lastCases
    · simp only [path,pt_tm]; fun_prop
    · simp only [path,pt_sp]; fun_prop


private def circ (θ : ℝ) (e : Dir) : Space :=
  WithLp.toLp 2 (Fin.snoc (fun i => -Real.sin θ * e i) (Real.cos θ))

private lemma circ_sp (θ : ℝ) (e : Dir) : sp (circ θ e) = -Real.sin θ • e := by
  ext i
  exact Fin.snoc_castSucc (α:=fun _ => ℝ) (Real.cos θ) (fun j => -Real.sin θ * e j) i

private lemma circ_tm (θ : ℝ) (e : Dir) : circ θ e 3 = Real.cos θ :=
  Fin.snoc_last (α:=fun _ => ℝ) (n:=3) (Real.cos θ) (fun i => -Real.sin θ * e i)

private lemma circ_norm (θ : ℝ) {e : Dir} (he : ‖e‖ = 1) : ‖circ θ e‖ = 1 := by
  have a := norm_sp (circ θ e)
  rw [circ_sp,circ_tm,norm_smul,norm_neg,he,mul_one,Real.norm_eq_abs,sq_abs,Real.sin_sq_add_cos_sq] at a
  nlinarith [norm_nonneg (circ θ e)]

lemma sum_sp (x q : Space) : ∑ i ∈ Finset.univ.erase 3, x i * q i = ⟪sp x,sp q⟫_ℝ := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_castSucc, PiLp.inner_apply]
  change (∑ i : Fin 3, x i.castSucc * q i.castSucc) + x 3*q 3 - x 3*q 3 = _
  rw [add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro i _
  simp [sp, RCLike.inner_apply, mul_comm]

private lemma match_circ {m : Measure Space} {f : Space → ℂ} (hm : Spec f m)
    {p : MP} {r : ℝ} (hp : On f r p) {e : Dir} (he : ‖e‖ = 1)
    (θ : ℝ) (hθ : 1/2 ≤ r * Real.cos θ) :
    at' p (path e (θ*I)) = ∫ q, F r e (θ*I) q ∂m := by
  have pe : path e (θ*I) = fun i => (circ θ e i : ℂ) := by
    funext i
    unfold path
    cases i using Fin.lastCases with
    | last =>
      rw [pt_tm,cosh_mul_I,← ofReal_cos]
      exact congrArg ofReal (circ_tm θ e).symm
    | cast i =>
      rw [pt_sp,sinh_mul_I]
      have hh : circ θ e i.castSucc = -Real.sin θ * e i :=
        congrArg (fun v : Dir => v i) (circ_sp θ e)
      rw [hh,ofReal_mul,ofReal_neg,ofReal_sin]
      linear_combination sin (θ:ℂ) * (e i : ℂ) * I_sq
  have ht : (r • circ θ e) 3 = r * Real.cos θ := by simp [circ_tm]
  rw [pe, ← hp _ (circ_norm θ he), hm.2 _ (ht.symm ▸ hθ)]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  have hs : sp (r • circ θ e) = r • sp (circ θ e) := rfl
  rw [weight, ht, sum_sp,hs,circ_sp, real_inner_smul_left,real_inner_smul_left,
    F,cosh_mul_I,sinh_mul_I]
  push_cast
  congr 1
  ring

lemma continuation {m : Measure Space} [IsFiniteMeasure m] {f : Space → ℂ} (hm : Spec f m)
    {p : MP} {r : ℝ} (hp : On f r p) (hr : 2 ≤ r) {η : ℝ} (hη : 0 ≤ η)
    (h : Real.exp η ≤ r) {e : Dir} (he : ‖e‖ = 1) :
    at' p (tubePoint η e) = ↑(∫ q, kernel r η e q ∂m) := by
  have t : Tendsto (fun θ : ℝ => (θ:ℂ)*I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! ((continuous_ofReal.mul continuous_const : Continuous (fun θ : ℝ => (θ:ℂ)*I)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:={0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      simp_all only [mem_compl_iff, mem_singleton_iff, not_false_eq_true, mul_eq_zero, ofReal_eq_zero, I_ne_zero, or_false]
  have freq : ∃ᶠ z in 𝓝[≠] (0:ℂ), at' p (path e z) = ∫ q, F r e z q ∂m := by
    apply t.frequently
    apply Eventually.frequently
    have l : Tendsto (fun θ => r*Real.cos θ) (𝓝[≠] (0:ℝ)) (𝓝 r) := by
      simpa using! ((continuous_const.mul Real.continuous_cos : Continuous (fun θ => r*Real.cos θ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:={0}ᶜ))
    filter_upwards [l.eventually (le_mem_nhds (show 1/2 < r by linarith))] with θ hθ
    exact match_circ hm hp he θ hθ
  let S := ofReal '' Icc 0 η
  have sub : S ⊆ U r := by
    rintro _ ⟨a,ha,rfl⟩
    exact mem_U ha.1 ((Real.exp_le_exp.mpr ha.2).trans h)
  have pc : IsPreconnected S := isPreconnected_Icc.image _ continuous_ofReal.continuousOn
  have a0 : (0:ℂ) ∈ S := ⟨0,⟨le_rfl,hη⟩,ofReal_zero⟩
  have aη : (η:ℂ) ∈ S := ⟨η,⟨hη,le_rfl⟩,rfl⟩
  have eq := (((path_diff p e).differentiableOn.analyticOnNhd (U_open r)).mono sub).eqOn_of_preconnected_of_frequently_eq
    ((hol hm.1 he r).mono sub) pc a0 freq aη
  have pe : path e η = tubePoint η e := by rw [tube_eq,path,ofReal_sinh,ofReal_cosh]
  dsimp only at eq
  rw [← pe,eq, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  simp only [kernel,F]
  push_cast
  rfl

