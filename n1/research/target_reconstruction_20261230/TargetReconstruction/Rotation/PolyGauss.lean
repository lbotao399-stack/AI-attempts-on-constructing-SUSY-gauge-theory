import TargetReconstruction.Rotation.PolyPatch
import TargetReconstruction.Rotation.PolyMoment

/-! # A two-dimensional Gaussian majorant for the angular integral -/

namespace TargetReconstruction.Rotation.Poly
open MeasureTheory Complex Filter Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

private def gauss (b c x : ℝ) := Real.exp (-b * (x+c)^2)

private lemma gauss_int {b : ℝ} (hb : 0 < b) (c : ℝ) : Integrable (gauss b c) :=
  (integrable_exp_neg_mul_sq hb).comp_add_right c

private lemma gauss_eq (b c : ℝ) : ∫ x, gauss b c x = Real.sqrt (Real.pi/b) :=
  (integral_add_right_eq_self (fun x => Real.exp (-b*x^2)) c).trans (integral_gaussian b)

private lemma proj (x : Plane) (v : Dir) :
    (x.1 + v 0)^2 + (x.2 + v 1)^2 ≤ ‖graph x + v‖^2 := by
  rw [← norm_sum, Fin.sum_univ_three]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma angular {q : Space} (hq : q ∈ ConeAt 3) (hp : 0 < q 3)
    (R : Dir ≃ₗᵢ[ℝ] Dir) {x : Plane} (hx : x ∈ patch) :
    let v := (q 3)⁻¹ • R.symm (sp q)
    q 3 / 2 * ((x.1 + v 0)^2 + (x.2 + v 1)^2) ≤ q 3 + ⟪R (graph x),sp q⟫_ℝ := by
  intro v
  have hv : ‖v‖ ≤ 1 := by
    rw [show v = (q 3)⁻¹ • R.symm (sp q) from rfl, norm_smul, R.symm.norm_map, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact cone hq)
  have h : ⟪R (graph x), sp q⟫_ℝ = q 3 * ⟪graph x, v⟫_ℝ := by
    rw [show v = (q 3)⁻¹ • R.symm (sp q) from rfl, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hp.ne',one_mul]
    simpa using (R.inner_map_map (graph x) (R.symm (sp q)))
  apply (mul_le_mul_of_nonneg_left (proj x v) (by positivity : 0 ≤ q 3 / 2)).trans
  rw [norm_add_sq_real,graph_norm hx,h]
  have := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv (n:=2)) hp.le
  linarith

private lemma lower {r η : ℝ} (hr : 4 ≤ r) (hlo : r/2 ≤ Real.exp η) :
    r^2/8 ≤ r*Real.sinh η := by
  have ha : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := Real.exp_le_exp.mp (show Real.exp 0 ≤ Real.exp η by rw [Real.exp_zero]; linarith)
    linarith)
  rw [Real.sinh_eq]
  nlinarith

private lemma major {r η : ℝ} (hr : 4 ≤ r) (hlo : r/2 ≤ Real.exp η) (hhi : Real.exp η ≤ r)
    (R : Dir ≃ₗᵢ[ℝ] Dir) {q : Space} (hq : q ∈ ConeAt 3) (hp : 0 < q 3)
    {x : Plane} (hx : x ∈ patch) :
    let v := (q 3)⁻¹ • R.symm (sp q)
    let b := r^2 * q 3 / 16
    kernel r η (R (graph x)) q ≤ Real.exp (-(q 3)/2) *
      (gauss b (v 0) x.1 * gauss b (v 1) x.2) := by
  intro v b
  unfold gauss kernel
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have a := angular hq hp R hx
  have k := lower hr hlo
  have s : 0 ≤ r*Real.sinh η := (by positivity : 0 ≤ r^2/8).trans k
  have g := mul_le_mul_of_nonneg_left a s
  let w := (x.1 + v 0)^2 + (x.2 + v 1)^2
  have h := mul_le_mul_of_nonneg_right k (by unfold w; positivity : 0 ≤ q 3/2 * w)
  have d := mul_le_mul_of_nonneg_right (margin hhi) hp.le
  unfold w at h
  change r*Real.sinh η * (q 3/2 * ((x.1+v 0)^2 + (x.2+v 1)^2)) ≤ _ at g
  unfold b
  linarith only [d,h,g]

private lemma average {r η : ℝ} (hr : 4 ≤ r) (hlo : r/2 ≤ Real.exp η) (hhi : Real.exp η ≤ r)
    (R : Dir ≃ₗᵢ[ℝ] Dir) {q : Space} (hq : q ∈ ConeAt 3) (hp : 0 < q 3) :
    (∫ x, kernel r η (R (graph x)) q ∂area) ≤ (16 * Real.pi / r^2) * moment q := by
  let v := (q 3)⁻¹ • R.symm (sp q)
  let b := r^2 * q 3 / 16
  have hr0 : 0 < r := by linarith
  have hb : 0 < b := by unfold b; positivity
  let f (x : Plane) := Real.exp (-(q 3)/2) * (gauss b (v 0) x.1 * gauss b (v 1) x.2)
  have fi : Integrable f := ((gauss_int hb (v 0)).mul_prod (gauss_int hb (v 1))).const_mul _
  have nn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun x => by
    change 0 ≤ f x
    unfold f gauss
    positivity
  have ct : Continuous (fun x => kernel r η (R (graph x)) q) := by
    unfold kernel; have := graph_cont; fun_prop
  apply (integral_mono_ae (ct.continuousOn.integrableOn_compact patch_compact)
    (fi.mono_measure Measure.restrict_le_self)
    (in_patch.mono fun x hx => major hr hlo hhi R hq hp hx)).trans
  apply (integral_mono_measure Measure.restrict_le_self nn fi).trans
  unfold f
  rw [integral_const_mul, show (volume : Measure Plane) = volume.prod volume from rfl,
    integral_prod_mul, gauss_eq, gauss_eq, ← sq, Real.sq_sqrt (by positivity)]
  unfold b moment
  exact le_of_eq (by field_simp)


private lemma mean {r η : ℝ} (hr : 4 ≤ r) (hlo : r/2 ≤ Real.exp η) (hhi : Real.exp η ≤ r)
    (R : Dir ≃ₗᵢ[ℝ] Dir) {m : Measure Space} [IsFiniteMeasure m] {f : Space → ℂ}
    (hm : Spec f m) (hf : Fall f) {p : MP} (hon : On f r p) :
    (∫ x, ‖at' p (tubePoint η (R (graph x)))‖ ∂area) ≤
      16 * Real.pi / r^2 * ∫ q, moment q ∂m := by
  have hη := Real.exp_le_exp.mp (show Real.exp 0 ≤ Real.exp η by rw [Real.exp_zero]; linarith)
  have ae : ∀ᵐ q ∂m, q ∈ ConeAt 3 := ae_iff.mpr hm.1
  let F (x : Plane) (q : Space) := kernel r η (R (graph x)) q
  have ct : Continuous (Function.uncurry F) := by
    have := graph_cont
    have := sp_cont
    unfold Function.uncurry F kernel
    fun_prop
  have fi : Integrable (Function.uncurry F) (area.prod m) := by
    apply (integrable_const (1 : ℝ)).mono' ct.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae in_patch,
      Measure.quasiMeasurePreserving_snd.ae ae] with z hz hq
    rw [Real.norm_of_nonneg (show 0 ≤ Function.uncurry F z from (Real.exp_pos _).le)]
    exact kernel_le (e:=R (graph z.1)) hη hhi (by rw [R.norm_map,graph_norm hz]) hq
  have eq : (∫ x, ‖at' p (tubePoint η (R (graph x)))‖ ∂area) =
      ∫ x, ∫ q, F x q ∂m ∂area := by
    refine integral_congr_ae (in_patch.mono fun x hx => ?_)
    dsimp only [F]
    rw [continuation (e:=R (graph x)) hm hon (by linarith) hη hhi (by rw [R.norm_map,graph_norm hx]),norm_real,
      Real.norm_of_nonneg (integral_nonneg (f:=kernel r η _) (fun _ => (Real.exp_pos _).le))]
  obtain ⟨pos,mi⟩ := moment_int hm hf
  rw [eq, integral_integral_swap fi, ← integral_const_mul]
  apply integral_mono_ae fi.integral_prod_right (mi.const_mul _)
  filter_upwards [ae,pos] with q hq hp using average hr hlo hhi R hq hp

lemma scalar {m : Measure Space} [IsFiniteMeasure m] {f : Space → ℂ}
    (hm : Spec f m) (d n : ℕ) (hf : n = 0 ∨ n = 2 ∧ Fall f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4 ≤ r → ∀ p : MP, p.totalDegree ≤ d → On f r p →
      Tube p r (C / r^n) := by
  rcases hf with rfl|⟨rfl,hf⟩
  · refine ⟨m.real Set.univ,by positivity,fun r hr p _ hon η hlo hhi e he => ?_⟩
    have hη := Real.exp_le_exp.mp (show Real.exp 0 ≤ Real.exp η by rw [Real.exp_zero]; linarith)
    have ae : ∀ᵐ q ∂m, q ∈ ConeAt 3 := ae_iff.mpr hm.1
    have bd := ae.mono (fun _ hq => kernel_le hη hhi he hq)
    have ct : Continuous (kernel r η e) := by unfold kernel; have := sp_cont; fun_prop
    have hi : Integrable (kernel r η e) m := by
      apply (integrable_const (1:ℝ)).mono' ct.aestronglyMeasurable
      exact bd.mono fun q h => by rwa [Real.norm_of_nonneg (show 0 ≤ kernel r η e q from (Real.exp_pos _).le)]
    rw [continuation hm hon (by linarith) hη hhi he,norm_real,
      Real.norm_of_nonneg (integral_nonneg (f:=kernel r η _) (fun _ => (Real.exp_pos _).le)),pow_zero, div_one]
    simpa using integral_mono_ae hi (integrable_const (1:ℝ)) bd
  · obtain ⟨M,hM,k⟩ := patch_bound d
    let C := M * (16 * Real.pi) * ∫ q, moment q ∂m
    refine ⟨|C|,abs_nonneg _,fun r hr p hp hon η hlo hhi e he => ?_⟩
    have h0 := graph_norm (show (0:Plane) ∈ patch from Metric.mem_closedBall_self (by norm_num))
    let R := (ℝ ∙ (graph 0 - e))ᗮ.reflection
    have hR : R (graph 0) = e := Submodule.reflection_sub (h0.trans he.symm)
    have a := (k p hp η R).trans (mul_le_mul_of_nonneg_left (mean hr hlo hhi R hm hf hon) hM)
    rw [hR] at a
    refine a.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_abs_self C) (sq_nonneg r)))
    unfold C
    ring

