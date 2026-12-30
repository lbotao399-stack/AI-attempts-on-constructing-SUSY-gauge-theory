import Recon.Proof.ShellTools
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The node `Sphere`: the integrals over the shell

Unequal exponents: a rotation of `z₀` or `z₁` by a phase. Equal exponents: the radial and the spherical integral separate, and the spherical integral
comes from the Gaussian integral of the same polynomial.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- The point with given complex coordinates. -/
def ptL : (ℂ × ℂ) ≃ₗ[ℝ] E4 :=
  { toFun := fun p => !₂[p.1.re, p.1.im, p.2.re, p.2.im]
    map_add' := fun p q => by ext i; fin_cases i <;> simp
    map_smul' := fun r p => by ext i; fin_cases i <;> simp
    invFun := fun u => (z u 0, z u 1)
    left_inv := fun p => by ext <;> simp [z]
    right_inv := fun u => by ext i; fin_cases i <;> simp [z] }
def pt : (ℂ × ℂ) ≃L[ℝ] E4 := ptL.toContinuousLinearEquiv

theorem z_pt (p : ℂ × ℂ) : z (pt p) 0 = p.1 ∧ z (pt p) 1 = p.2 := by
  have := pt.symm_apply_apply p
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
theorem pt_z (u : E4) : pt (z u 0, z u 1) = u := pt.apply_symm_apply u
theorem norm_sq_z (u : E4) : ‖u‖ ^ 2 = ‖z u 0‖ ^ 2 + ‖z u 1‖ ^ 2 := by
  have := normSq_z u
  rw [mul_conj', mul_conj'] at this
  exact_mod_cast this.symm

/-! ## Unequal exponents -/

/-- The rotation of `z₀` and `z₁` by phases. -/
theorem exists_phase (w w' : ℂ) (h : ‖w‖ = 1) (h' : ‖w'‖ = 1) : ∃ R : E4 ≃ₗᵢ[ℝ] E4, ∀ u, z (R u) 0 = w * z u 0 ∧ z (R u) 1 = w' * z u 1 := by
  let M : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ := (LinearMap.mulLeft ℝ w).prodMap (LinearMap.mulLeft ℝ w')
  let L : E4 →ₗᵢ[ℝ] E4 := ⟨pt.toLinearMap ∘ₗ M ∘ₗ pt.symm.toLinearMap, fun u => by
    have e : z (pt (M (pt.symm u))) 0 = w * z u 0 ∧ z (pt (M (pt.symm u))) 1 = w' * z u 1 := z_pt _
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖pt (M (pt.symm u))‖ ^ 2 = _
    rw [norm_sq_z, norm_sq_z u, e.1, e.2, norm_mul, norm_mul, h, h', one_mul, one_mul]⟩
  exact ⟨L.toLinearIsometryEquiv rfl, fun u => z_pt _⟩

theorem phase {a i : ℕ} (h : a ≠ i) : ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ a * starRingEnd ℂ w ^ i = -1 := by
  have n : (a : ℂ) - i ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne h)
  refine ⟨exp ((Real.pi / (a - i) : ℝ) * I), norm_exp_ofReal_mul_I _, ?_⟩
  rw [← Complex.exp_conj, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, map_mul, conj_ofReal, conj_I, ← exp_pi_mul_I]
  congr 1
  push_cast
  field_simp
  ring

/-- A function that changes its sign under an isometry has the integral zero. -/
theorem integral_odd (R : E4 ≃ₗᵢ[ℝ] E4) (f : E4 → ℂ) (h : ∀ u, f (R u) = -f u) : ∫ u, f u = 0 := by
  have := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding f
  simp only [h, integral_neg] at this
  linear_combination (-(1 : ℂ) / 2) * this

/-! ## Equal exponents -/

/-- The radial and the spherical integral of a homogeneous function separate. -/
theorem separate (A : E4 → ℂ) (n : ℕ) (hA : ∀ (r : ℝ) u, 0 < r → A (r • u) = (r : ℂ) ^ n * A u) (h : ℝ → ℂ) :
    ∫ u, A u * h ‖u‖ = (∫ ω, A ω.1 ∂(volume : Measure E4).toSphere) * ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ (n + 3) * h r := by
  let G (p : Metric.sphere (0 : E4) 1 × Set.Ioi (0 : ℝ)) : ℂ := A p.1 * ((p.2.1 : ℂ) ^ n * h p.2)
  have d : Module.finrank ℝ E4 - 1 = 3 := by simp
  calc
    _ = ∫ x : ({0}ᶜ : Set E4), A x.1 * h ‖x.1‖ ∂((volume : Measure E4).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl fun x => A x * h ‖x‖, MeasureTheory.restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set E4), G (homeomorphUnitSphereProd E4 x) ∂((volume : Measure E4).comap Subtype.val) := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      have hx : 0 < ‖x.1‖ := norm_pos_iff.2 x.2
      have e := hA ‖x.1‖ (‖x.1‖⁻¹ • x.1) hx
      rw [smul_inv_smul₀ hx.ne'] at e
      simp only [G, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
      rw [e]; ring
    _ = ∫ p, G p ∂(volume : Measure E4).toSphere.prod (.volumeIoiPow (Module.finrank ℝ E4 - 1)) :=
      (volume : Measure E4).measurePreserving_homeomorphUnitSphereProd.integral_comp (Homeomorph.measurableEmbedding _) G
    _ = (∫ ω, A ω.1 ∂(volume : Measure E4).toSphere) * ∫ r : Set.Ioi (0 : ℝ), (r.1 : ℂ) ^ n * h r.1 ∂.volumeIoiPow (Module.finrank ℝ E4 - 1) :=
      integral_prod_mul (fun ω : Metric.sphere (0 : E4) 1 => A ω.1) fun r : Set.Ioi (0 : ℝ) => (r.1 : ℂ) ^ n * h r.1
    _ = _ := by
      rw [d]
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
        integral_subtype_comap measurableSet_Ioi fun a : ℝ => Real.toNNReal (a ^ 3) • ((a : ℂ) ^ n * h a)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp only [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), real_smul]
      push_cast; ring

theorem gauss_C (i : ℕ) : ∫ w : ℂ, (‖w‖ : ℂ) ^ (2 * i) * (Real.exp (-‖w‖ ^ 2) : ℂ) = Real.pi * i.factorial := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * i : ℕ)) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * i)])
  rw [show ((2 * i : ℕ) + 2 : ℝ) / 2 = i + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [← ofReal_natCast, ← ofReal_mul, ← h, ← integral_complex_ofReal]
  push_cast; rfl

theorem gauss_radial (n : ℕ) : ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ (2 * n + 3) * (Real.exp (-r ^ 2) : ℂ) = (n + 1).factorial / 2 := by
  have h := _root_.integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * n + 3 : ℕ)) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n + 3)])
  rw [show ((2 * n + 3 : ℕ) + 1 : ℝ) / 2 = (n + 1 : ℕ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [show ((n + 1).factorial : ℂ) / 2 = ((1 / 2 * (n + 1).factorial : ℝ) : ℂ) by push_cast; ring, ← h, ← integral_complex_ofReal]
  push_cast; rfl

/-- The factor between the Lebesgue measures of `ℂ × ℂ` and `E4`. -/
theorem exists_factor : ∃ c : ℂ, c ≠ 0 ∧ ∀ f : E4 → ℂ, ∫ p : ℂ × ℂ, f (pt p) = c * ∫ u, f u := by
  haveI : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := inferInstanceAs ((volume : Measure ℂ).prod volume).IsAddHaarMeasure
  haveI : ((volume : Measure (ℂ × ℂ)).map pt).IsAddHaarMeasure := pt.isAddHaarMeasure_map _
  have e := Measure.isAddLeftInvariant_eq_smul ((volume : Measure (ℂ × ℂ)).map pt) (volume : Measure E4)
  refine ⟨(Measure.addHaarScalarFactor ((volume : Measure (ℂ × ℂ)).map pt) (volume : Measure E4) : ℝ), ?_, fun f => ?_⟩
  · exact ofReal_ne_zero.2 (NNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne')
  · refine (pt.toHomeomorph.measurableEmbedding.integral_map (μ := volume) f).symm.trans ?_
    refine (congrArg (fun m => ∫ y, f y ∂m) e).trans ?_
    beta_reduce
    rw [integral_smul_nnreal_measure, NNReal.smul_def, real_smul]

/-- The monomial with equal exponents. -/
def mon (i j : ℕ) (u : E4) : ℂ := z u 0 ^ i * z u 1 ^ j * (starRingEnd ℂ (z u 0) ^ i * starRingEnd ℂ (z u 1) ^ j)
theorem mon_eq (i j u) : mon i j u = (‖z u 0‖ : ℂ) ^ (2 * i) * (‖z u 1‖ : ℂ) ^ (2 * j) := by
  rw [pow_mul, pow_mul, ← mul_conj', ← mul_conj', mul_pow, mul_pow, mon]; ring
theorem mon_smul (i j : ℕ) (r : ℝ) (u) : mon i j (r • u) = (r : ℂ) ^ (2 * (i + j)) * mon i j u := by
  have e (β) : z (r • u) β = r * z u β := by fin_cases β <;> simp [z] <;> ring
  simp only [mon, e, map_mul, conj_ofReal]; ring

/-- The spherical integral of the monomial. -/
theorem sphere_mon : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j,
    ∫ ω, mon i j ω.1 ∂(volume : Measure E4).toSphere = 2 * κ * (i.factorial * j.factorial / (i + j + 1).factorial) := by
  obtain ⟨c, hc, e⟩ := exists_factor
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨Real.pi ^ 2 / c, div_ne_zero (pow_ne_zero 2 hπ) hc, fun i j => ?_⟩
  have h₁ := separate (mon i j) _ (fun r u _ => mon_smul i j r u) fun r => (Real.exp (-r ^ 2) : ℂ)
  rw [gauss_radial] at h₁
  have h₂ : ∫ p : ℂ × ℂ, mon i j (pt p) * (Real.exp (-‖pt p‖ ^ 2) : ℂ) = (Real.pi * i.factorial) * (Real.pi * j.factorial) := by
    rw [← gauss_C, ← gauss_C]
    refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_)) (integral_prod_mul (μ := volume) (ν := volume)
      (fun w : ℂ => (‖w‖ : ℂ) ^ (2 * i) * (Real.exp (-‖w‖ ^ 2) : ℂ)) fun w : ℂ => (‖w‖ : ℂ) ^ (2 * j) * (Real.exp (-‖w‖ ^ 2) : ℂ))
    simp only [mon_eq, norm_sq_z, (z_pt p).1, (z_pt p).2, neg_add, Real.exp_add, ofReal_mul]; ring
  rw [e fun u => mon i j u * (Real.exp (-‖u‖ ^ 2) : ℂ), h₁] at h₂
  have f : ((i + j + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp at h₂ ⊢
  linear_combination h₂

theorem sphere (C : Cut) : Sphere := by
  obtain ⟨κ, hκ, hs⟩ := sphere_mon
  refine ⟨κ, hκ, fun a b i j => ?_⟩
  simp only [dcut_shell C]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have s := separate (mon a b) _ (fun r u _ => mon_smul a b r u) fun r => ((-(r * deriv prof r) / 2 : ℝ) : ℂ) / ((r : ℂ) ^ 2) ^ (a + b + 2)
    simp only [mon, ← mul_div_assoc] at s
    rw [s]
    have t : ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ (2 * (a + b) + 3) * ((-(r * deriv prof r) / 2 : ℝ) : ℂ) / ((r : ℂ) ^ 2) ^ (a + b + 2) = 1 / 2 := by
      have e : ∀ r ∈ Set.Ioi (0 : ℝ), (r : ℂ) ^ (2 * (a + b) + 3) * ((-(r * deriv prof r) / 2 : ℝ) : ℂ) / ((r : ℂ) ^ 2) ^ (a + b + 2) =
          ((-(1 / 2) * deriv prof r : ℝ) : ℂ) := fun r hr => by
        have n : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hr)
        rw [div_eq_iff (pow_ne_zero _ (pow_ne_zero _ n))]
        push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_complex_ofReal, integral_const_mul, prof_integral C]; norm_num
    have := hs a b
    simp only [mon] at this
    rw [t, this]; ring
  · obtain ⟨w, w', hw, hw', e⟩ : ∃ w w' : ℂ, ‖w‖ = 1 ∧ ‖w'‖ = 1 ∧ (w ^ a * starRingEnd ℂ w ^ i) * (w' ^ b * starRingEnd ℂ w' ^ j) = -1 := by
      by_cases ha : a = i
      · obtain ⟨w, h₁, h₂⟩ := phase fun hb : b = j => h ⟨ha, hb⟩
        exact ⟨1, w, by simp, h₁, by simp [h₂]⟩
      · obtain ⟨w, h₁, h₂⟩ := phase ha
        exact ⟨w, 1, h₁, by simp, by simp [h₂]⟩
    obtain ⟨R, hR⟩ := exists_phase w w' hw hw'
    refine integral_odd R _ fun u => ?_
    rw [(hR u).1, (hR u).2, R.norm_map, map_mul, map_mul, ← neg_div]
    congr 1
    linear_combination (z u 0 ^ a * z u 1 ^ b * (starRingEnd ℂ (z u 0) ^ i * starRingEnd ℂ (z u 1) ^ j) * ((-(‖u‖ * deriv prof ‖u‖) / 2 : ℝ) : ℂ)) * e

example : Cut → Sphere := sphere

end Recon.Free
