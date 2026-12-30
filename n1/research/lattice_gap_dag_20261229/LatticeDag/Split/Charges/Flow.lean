import LatticeDag.Split.Charges.Ode
import LatticeDag.Split.Charges.WardLabels

/-!
# Two-point words under dilations

`r ∂_r ω(B(f_r) B'(g_r)) = -ω(B((x·∂f)_r) B'(g_r)) - ω(B(f_r) B'((x·∂g)_r))`, from the kernel at different points.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Decay

open LatticeDag.Xi LatticeDag.Charges LatticeDag.WardLabels

variable {T : Theory}

/-- `x_ν f(x)`. -/
def xT (ν : Fin 4) : Test →L[ℂ] Test := SchwartzMap.smulLeftCLM ℂ (fun x : E4 => ((x ν : ℝ) : ℂ))

theorem xT_apply (ν : Fin 4) (f : Test) (x : E4) : xT ν f x = (x ν : ℂ) * f x := by
  have tg : (fun x : E4 => ((x ν : ℝ) : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj ν : E4 →L[ℝ] ℝ)).hasTemperateGrowth
  exact SchwartzMap.smulLeftCLM_apply_apply tg f x

theorem xT_support (ν : Fin 4) (f : Test) : tsupport (xT ν f) ⊆ tsupport f :=
  closure_mono fun x hx => by
    intro z; exact hx (by rw [xT_apply, z, mul_zero])

/-- `x · ∂f`. -/
def eul (f : Test) : Test := ∑ ν, xT ν (partialT ν f)

theorem eul_apply (f : Test) (x : E4) : eul f x = fderiv ℝ f x x := by
  have e : x = ∑ ν, x ν • EuclideanSpace.single ν (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_four]
  have s : eul f x = ∑ ν, xT ν (partialT ν f) x := by
    simp only [eul, Fin.sum_univ_four, SchwartzMap.add_apply]
  rw [s]
  conv_rhs => rw [e, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [xT_apply, map_smul, ← e]
  change _ = ((x ν : ℝ)) • partialT ν f x
  rw [Complex.real_smul]

theorem eul_support (f : Test) : tsupport (eul f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra n
  have : fderiv ℝ f x = 0 := image_eq_zero_of_nmem_tsupport fun h => n (tsupport_fderiv_subset ℝ h)
  exact hx (by rw [eul_apply, this]; rfl)

theorem dilate_support {r : ℝ} (hr : 0 < r) (f : Test) {x : E4} (h : x ∈ tsupport (dilate r f)) : r⁻¹ • x ∈ tsupport f := by
  have c : Continuous fun x : E4 => r⁻¹ • x := continuous_const_smul _
  refine closure_minimal (s := support (dilate r f)) (t := (fun x : E4 => r⁻¹ • x) ⁻¹' tsupport f) (fun y hy => ?_)
    ((isClosed_tsupport _).preimage c) h
  exact subset_tsupport _ (by rw [mem_support, dilate_apply hr.ne'] at hy; exact hy)

theorem dilate_compact {r : ℝ} (hr : 0 < r) {f : Test} (h : HasCompactSupport f) : HasCompactSupport (dilate r f) := by
  refine (h.isCompact.image (continuous_const_smul r)).of_isClosed_subset (isClosed_tsupport _) fun x hx =>
    ⟨r⁻¹ • x, dilate_support hr f hx, ?_⟩
  simp [smul_smul, hr.ne']

theorem dilate_disjoint {r : ℝ} (hr : 0 < r) {f g : Test} (h : Disjoint (tsupport f) (tsupport g)) :
    Disjoint (tsupport (dilate r f)) (tsupport (dilate r g)) :=
  Set.disjoint_left.2 fun _ a b => Set.disjoint_left.1 h (dilate_support hr f a) (dilate_support hr g b)

theorem eul_dilate {r : ℝ} (hr : 0 < r) (f : Test) : eul (dilate r f) = dilate r (eul f) := by
  ext x
  have e : (dilate r f : E4 → ℂ) = f ∘ fun x => r⁻¹ • x := funext fun x => dilate_apply hr.ne' f x
  have d : HasFDerivAt (dilate r f : E4 → ℂ) ((fderiv ℝ f (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E4)) x := by
    rw [e]
    exact (f.differentiableAt.hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul r⁻¹)
  rw [eul_apply, dilate_apply hr.ne', eul_apply, d.fderiv]; rfl

theorem dilate_deriv (f : Test) (x : E4) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => dilate r f x) (-((r : ℂ)⁻¹ * dilate r (eul f) x)) r := by
  have d1 : HasDerivAt (fun r : ℝ => r⁻¹ • x) ((-(r ^ 2)⁻¹) • x) r := (hasDerivAt_inv hr.ne').smul_const x
  have d2 := (f.differentiableAt (x := r⁻¹ • x)).hasFDerivAt.comp_hasDerivAt r d1
  refine (d2.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [dilate_apply hr.ne', eul_apply, show (-(r ^ 2)⁻¹) • x = (-r⁻¹) • (r⁻¹ • x) by rw [smul_smul]; congr 1; field_simp; ring, map_smul,
      Complex.real_smul]
    push_cast; ring
  · filter_upwards [lt_mem_nhds hr] with s hs using dilate_apply (ne_of_gt hs) f x

theorem sepA_two {f g : Test} : SepA [f, g] ↔ HasCompactSupport f ∧ HasCompactSupport g ∧ Disjoint (tsupport f) (tsupport g) := by
  simp [SepA, and_assoc]

theorem two (K : Ker T.L) {ω : Word T.L → ℂ} (R : Rep K ω) (u u' : T.L) {f g : Test} (s : SepA [f, g]) :
    ω [(u, f), (u', g)] = ∫ x : Fin 2 → E4, K 2 x ![u, u'] * (f (x 0) * g (x 1)) := by
  obtain ⟨a, b, d⟩ := sepA_two.1 s
  have h := R 2 ![(u, f), (u', g)] ⟨fun j => by fin_cases j <;> simpa, fun i j n => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl n | exact d | exact d.symm⟩
  have e : List.ofFn ![(u, f), (u', g)] = [(u, f), (u', g)] := rfl
  rw [e] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Fin.prod_univ_two]
  congr 2
  ext j; fin_cases j <;> rfl

/-- **The flow of dilations on two-point words.** -/
theorem flow {K : Ker T.L} (cl : Clauses T K) {ω : Word T.L → ℂ} (R : Rep K ω) (u u' : T.L) {f g : Test} (s : SepA [f, g]) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => ω [(u, dilate r f), (u', dilate r g)])
      (-((r : ℂ)⁻¹ * (ω [(u, dilate r (eul f)), (u', dilate r g)] + ω [(u, dilate r f), (u', dilate r (eul g))]))) r := by
  obtain ⟨cf, cg, d⟩ := sepA_two.1 s
  have sep {r : ℝ} (hr : 0 < r) {f' g' : Test} (hf : tsupport f' ⊆ tsupport f) (hg : tsupport g' ⊆ tsupport g) :
      SepA [dilate r f', dilate r g'] :=
    sepA_two.2 ⟨dilate_compact hr (cf.of_isClosed_subset (isClosed_tsupport _) hf), dilate_compact hr (cg.of_isClosed_subset (isClosed_tsupport _) hg),
      dilate_disjoint hr (d.mono hf hg)⟩
  let k : (Fin 2 → E4) → ℂ := fun x => K 2 x ![u, u']
  -- all configurations that occur
  let S : Set (Fin 2 → E4) := (fun p : ℝ × (E4 × E4) => ![p.1 • p.2.1, p.1 • p.2.2]) '' (Set.Icc (r / 2) (2 * r) ×ˢ (tsupport f ×ˢ tsupport g))
  have S_c : IsCompact S := (isCompact_Icc.prod (cf.isCompact.prod cg.isCompact)).image
    (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)
  have S_i : S ⊆ {x | Injective x} := by
    rintro _ ⟨⟨ρ, y, z⟩, ⟨h, hy, hz⟩, rfl⟩
    have ρ0 : ρ ≠ 0 := by have := h.1; intro e; simp only [e] at this; linarith
    have ne : ρ • y ≠ ρ • z := fun e => Set.disjoint_left.1 d hy (smul_right_injective _ ρ0 e ▸ hz)
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e ne | exact absurd e.symm ne
  have out {ρ : ℝ} (h : ρ ∈ Set.Icc (r / 2) (2 * r)) {f' g' : Test} (hf : tsupport f' ⊆ tsupport f) (hg : tsupport g' ⊆ tsupport g)
      {x : Fin 2 → E4} (hx : x ∉ S) : dilate ρ f' (x 0) * dilate ρ g' (x 1) = 0 := by
    have ρ0 : 0 < ρ := by linarith [h.1]
    by_contra n
    refine hx ⟨(ρ, ρ⁻¹ • x 0, ρ⁻¹ • x 1), ⟨h, hf (dilate_support ρ0 f' (subset_tsupport _ (left_ne_zero_of_mul n))),
      hg (dilate_support ρ0 g' (subset_tsupport _ (right_ne_zero_of_mul n)))⟩, ?_⟩
    ext j
    fin_cases j <;> simp [smul_smul, ρ0.ne']
  have kc : ContinuousOn k S := ((cl.smooth 2 ![u, u']).continuousOn).mono S_i
  obtain ⟨M, hM⟩ := S_c.exists_bound_of_continuousOn kc
  have sup (h : Test) : ∃ C, ∀ x, ‖h x‖ ≤ C := by
    obtain ⟨C, -, hC⟩ := h.decay 0 0
    exact ⟨C, fun x => by simpa using hC x⟩
  obtain ⟨Cf, hCf⟩ := sup f
  obtain ⟨Cg, hCg⟩ := sup g
  obtain ⟨Df, hDf⟩ := sup (eul f)
  obtain ⟨Dg, hDg⟩ := sup (eul g)
  have dn {ρ : ℝ} (h : 0 < ρ) {f' : Test} {C : ℝ} (hC : ∀ x, ‖f' x‖ ≤ C) (x) : ‖dilate ρ f' x‖ ≤ C := by rw [dilate_apply h.ne']; exact hC _
  -- integrability
  have int {ρ : ℝ} (h : ρ ∈ Set.Icc (r / 2) (2 * r)) {f' g' : Test} (hf : tsupport f' ⊆ tsupport f) (hg : tsupport g' ⊆ tsupport g) :
      Integrable fun x : Fin 2 → E4 => k x * (dilate ρ f' (x 0) * dilate ρ g' (x 1)) := by
    have c : ContinuousOn (fun x : Fin 2 → E4 => k x * (dilate ρ f' (x 0) * dilate ρ g' (x 1))) S :=
      kc.mul (Continuous.continuousOn (((dilate ρ f').continuous.comp (continuous_apply 0)).mul ((dilate ρ g').continuous.comp (continuous_apply 1))))
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 (c.integrableOn_compact S_c)
    by_contra n
    exact hx (by simp only [out h hf hg n, mul_zero])
  have rI : r ∈ Set.Icc (r / 2) (2 * r) := ⟨by linarith, by linarith⟩
  have nb : Set.Ioo (r / 2) (2 * r) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (ε := r / 2) (x₀ := r)
    (F := fun (ρ : ℝ) (x : Fin 2 → E4) => k x * (dilate ρ f (x 0) * dilate ρ g (x 1)))
    (F' := fun (ρ : ℝ) (x : Fin 2 → E4) => k x * (-((ρ : ℂ)⁻¹ * dilate ρ (eul f) (x 0)) * dilate ρ g (x 1) +
      dilate ρ f (x 0) * -((ρ : ℂ)⁻¹ * dilate ρ (eul g) (x 1))))
    (bound := S.indicator fun _ => M * ((r / 2)⁻¹ * Df * Cg + Cf * ((r / 2)⁻¹ * Dg)))
  have bl : ∀ ρ ∈ Metric.ball r (r / 2), ρ ∈ Set.Ioo (r / 2) (2 * r) := fun ρ h => by
    rw [Real.ball_eq_Ioo] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have k2 := key (half_pos hr) ?_ (int rI le_rfl le_rfl) ?_ ?_ ?_ ?_
  · refine (k2.2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [nb] with ρ h
      exact two K R u u' (sep (by linarith [h.1]) le_rfl le_rfl)
    · rw [two K R _ _ (sep hr (eul_support f) le_rfl), two K R _ _ (sep hr le_rfl (eul_support g)),
        ← integral_add (int rI (eul_support f) le_rfl) (int rI le_rfl (eul_support g)), ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [k]; ring
  · filter_upwards [nb] with ρ h using (int ⟨h.1.le, h.2.le⟩ le_rfl le_rfl).aestronglyMeasurable
  · have i := ((int rI (eul_support f) (le_refl (tsupport g))).add (int rI (le_refl (tsupport f)) (eul_support g))).const_mul (-(r : ℂ)⁻¹)
    refine i.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  · refine Eventually.of_forall fun x ρ h => ?_
    replace h := bl ρ h
    have h' : ρ ∈ Set.Icc (r / 2) (2 * r) := ⟨h.1.le, h.2.le⟩
    have ρ0 : 0 < ρ := by linarith [h.1]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, norm_mul]
      have M0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
      have i1 : ‖((ρ : ℂ)⁻¹)‖ ≤ (r / 2)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ρ0.le]
        exact inv_anti₀ (by linarith) h'.1
      refine mul_le_mul (hM x hx) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) M0
      · rw [norm_mul, norm_neg, norm_mul]
        have := dn ρ0 hDf (x 0)
        have := dn ρ0 hCg (x 1)
        have : 0 ≤ Df := (norm_nonneg _).trans (hDf 0)
        gcongr
      · rw [norm_mul, norm_neg, norm_mul]
        have := dn ρ0 hDg (x 1)
        have := dn ρ0 hCf (x 0)
        have : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0)
        gcongr
    · rw [Set.indicator_of_not_mem hx]
      have a := out h' (eul_support f) (le_refl (tsupport g)) hx
      have b := out h' (le_refl (tsupport f)) (eul_support g) hx
      refine le_of_eq (norm_eq_zero.2 ?_)
      linear_combination (-(ρ : ℂ)⁻¹ * k x) * a - (ρ : ℂ)⁻¹ * k x * b
  · exact (integrable_indicator_iff S_c.measurableSet).2 (integrableOn_const.2 (Or.inr S_c.measure_lt_top))
  · refine Eventually.of_forall fun x ρ h => ?_
    replace h := bl ρ h
    have ρ0 : 0 < ρ := by linarith [h.1]
    exact ((dilate_deriv f (x 0) ρ0).mul (dilate_deriv g (x 1) ρ0)).const_mul _

end LatticeDag.Decay
