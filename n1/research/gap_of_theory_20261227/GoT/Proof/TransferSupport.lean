import GoT.Compat
import GoT.Lib.Band
import GoT.Lib.Move
import GoT.Stmt.LowEnergy
import GoT.Stmt.TransferSupport

/-!
# Transfers between vectors of bounded energy

`elt_conv`: `⟨w, φ_V(χ * f) v⟩ = ∫ χ(z) ⟨w, φ_V(f(· - z)) v⟩ dz`. `elt_ker`: between vectors fixed by a
smear `b`, `⟨w, φ_V(f) v⟩ = ∫ ⟨U(s) w, φ_V(k_s * f) v⟩ ds` where the symbol of `k_s` lives on the
differences of the support of the symbol of `b`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform GoT.LineDeriv
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.TransferSupport

/-! ## Translated tests -/

/-- Finite suprema of Schwartz seminorms. -/
abbrev sn (S : Finset (ℕ × ℕ)) (f : Test) : ℝ := S.sup (schwartzSeminormFamily ℂ E4 ℂ) f

/-- Translation of a test. -/
abbrev tr (a : E4) : Test →L[ℂ] Test := SchwartzMap.compSubConstCLM ℂ a

theorem iter_tr (n : ℕ) (f : Test) (y x : E4) :
    iteratedFDeriv ℝ n (tr y f) x = iteratedFDeriv ℝ n f (x - y) :=
  congrFun (iteratedFDeriv_comp_sub' (𝕜 := ℝ) (f := f) n y) x

theorem semi_tr (k n : ℕ) (g : Test) : ∃ C, 0 ≤ C ∧ ∀ y,
    SchwartzMap.seminorm ℂ k n (tr y g) ≤ C * (1 + ‖y‖) ^ k := by
  refine ⟨2 ^ (k - 1) * (SchwartzMap.seminorm ℂ k n g + SchwartzMap.seminorm ℂ 0 n g),
    by positivity, fun y => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  rw [iter_tr]
  have a : ‖x‖ ^ k ≤ 2 ^ (k - 1) * (‖x - y‖ ^ k + ‖y‖ ^ k) := by
    refine le_trans ?_ (add_pow_le (norm_nonneg _) (norm_nonneg _) k)
    gcongr
    simpa using norm_add_le (x - y) y
  have b := SchwartzMap.le_seminorm ℂ k n g (x - y)
  have c := SchwartzMap.le_seminorm ℂ 0 n g (x - y)
  rw [pow_zero, one_mul] at c
  have e1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg y])
  have e2 : ‖y‖ ^ k ≤ (1 + ‖y‖) ^ k := by gcongr; linarith
  calc _ ≤ 2 ^ (k - 1) * (‖x - y‖ ^ k + ‖y‖ ^ k) * ‖iteratedFDeriv ℝ n g (x - y)‖ := by gcongr
    _ = 2 ^ (k - 1) * (‖x - y‖ ^ k * ‖iteratedFDeriv ℝ n g (x - y)‖ +
        ‖y‖ ^ k * ‖iteratedFDeriv ℝ n g (x - y)‖) := by ring
    _ ≤ 2 ^ (k - 1) * (SchwartzMap.seminorm ℂ k n g * (1 + ‖y‖) ^ k +
        (1 + ‖y‖) ^ k * SchwartzMap.seminorm ℂ 0 n g) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact b.trans (le_mul_of_one_le_right (by positivity) e1)
      · exact mul_le_mul e2 c (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem semi_cont (k n : ℕ) (g : Test) : ∃ C, 0 ≤ C ∧ ∀ y, ‖y‖ ≤ 1 →
    SchwartzMap.seminorm ℂ k n (tr y g - g) ≤ C * ‖y‖ := by
  obtain ⟨C, C0, hC⟩ := semi_tr k (n + 1) g
  refine ⟨C * 2 ^ k, by positivity, fun y hy => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  have e : iteratedFDeriv ℝ n (tr y g - g : Test) x =
      iteratedFDeriv ℝ n g (x - y) - iteratedFDeriv ℝ n g x := by
    rw [← iter_tr]
    exact iteratedFDeriv_sub_apply ((tr y g).smooth n).contDiffAt (g.smooth n).contDiffAt
  have df (z : E4) : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) z :=
    (g.smooth (n + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n) z
  have b (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) g (x - t • y)‖ ≤ C * 2 ^ k := by
    rw [← iter_tr]
    refine (SchwartzMap.le_seminorm ℂ k (n + 1) _ x).trans ((hC _).trans ?_)
    have : ‖t • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_one₀ ht.2 (norm_nonneg _) hy
    gcongr
    linarith
  have m := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => (‖x‖ ^ k) • iteratedFDeriv ℝ n g (x - t • y))
    (f' := fun t : ℝ => (‖x‖ ^ k) • fderiv ℝ (iteratedFDeriv ℝ n g) (x - t • y) (-y))
    (C := C * 2 ^ k * ‖y‖)
    (fun t _ => by
      have a : HasDerivAt (fun r : ℝ => x - r • y) (-y) t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_sub x
      exact (((df _).hasFDerivAt.comp_hasDerivAt t a).const_smul (‖x‖ ^ k)).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_smul, norm_pow, norm_norm]
      calc _ ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ (n + 1) g (x - t • y)‖ * ‖y‖) := by
            gcongr
            rw [← norm_fderiv_iteratedFDeriv, ← norm_neg y]
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) g (x - t • y)‖ * ‖y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (b t ⟨ht.1, ht.2.le⟩) (norm_nonneg _))
  simp only [one_smul, zero_smul, sub_zero] at m
  rw [← smul_sub, norm_smul, norm_pow, norm_norm] at m
  rw [e]
  exact m

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem sn_growth (S : Finset (ℕ × ℕ)) (g : Test) : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ y,
    sn S (tr y g) ≤ C * (1 + ‖y‖) ^ M := by
  choose C C0 hC using fun i : ℕ × ℕ => semi_tr i.1 i.2 g
  have C0' := Finset.sum_nonneg fun i (_ : i ∈ S) => C0 i
  refine ⟨∑ i ∈ S, C i, S.sup Prod.fst, C0', fun y => ?_⟩
  refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => (hC i y).trans ?_
  have : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  gcongr
  · exact Finset.single_le_sum (fun i _ => C0 i) hi
  · exact this
  · exact Finset.le_sup (f := Prod.fst) hi

theorem sn_cont (S : Finset (ℕ × ℕ)) (g : Test) : ∃ C, 0 ≤ C ∧ ∀ y, ‖y‖ ≤ 1 →
    sn S (tr y g - g) ≤ C * ‖y‖ := by
  choose C C0 hC using fun i : ℕ × ℕ => semi_cont i.1 i.2 g
  have C0' := Finset.sum_nonneg fun i (_ : i ∈ S) => C0 i
  refine ⟨∑ i ∈ S, C i, C0', fun y hy => ?_⟩
  refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => (hC i y hy).trans ?_
  gcongr
  exact Finset.single_le_sum (fun i _ => C0 i) hi

theorem tr_tr (a b : E4) (g : Test) : tr a (tr b g) = tr (a + b) g := by
  ext x; simp only [SchwartzMap.compSubConstCLM_apply]; congr 1; abel

/-- Bounded linear maps are continuous along translations. -/
theorem cont_tr (J : Test →ₗ[ℂ] Y) (S : Finset (ℕ × ℕ)) (C : ℝ) (b : ∀ f, ‖J f‖ ≤ C * sn S f)
    (g : Test) : Continuous fun x => J (tr x g) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨D, D0, hD⟩ := sn_cont S (tr x g)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have t : Tendsto (fun y => |C| * (D * ‖y - x‖)) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y => |C| * (D * ‖y - x‖) := by fun_prop
    simpa using this.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  have hy : ‖y - x‖ ≤ 1 := by simpa [dist_eq_norm] using hy
  have e : J (tr y g) - J (tr x g) = J (tr (y - x) (tr x g) - tr x g) := by
    rw [tr_tr, sub_add_cancel, map_sub]
  rw [e]
  calc _ ≤ C * _ := b _
    _ ≤ |C| * _ := by gcongr; exact le_abs_self C
    _ ≤ _ := by gcongr; exact hD _ hy

theorem int_tr (J : Test →ₗ[ℂ] Y) (S : Finset (ℕ × ℕ)) (C : ℝ) (b : ∀ f, ‖J f‖ ≤ C * sn S f)
    (h g : Test) : Integrable fun x => h x • J (tr x g) := by
  obtain ⟨D, M, D0, hD⟩ := sn_growth S g
  have i : Integrable fun x : E4 => |C| * D * (2 ^ M * (‖h x‖ + ‖x‖ ^ M * ‖h x‖)) :=
    ((h.integrable.norm.add (h.integrable_pow_mul volume M)).const_mul _).const_mul _
  refine i.mono' (h.continuous.smul (cont_tr J S C b g)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  have p : (1 + ‖x‖) ^ M ≤ 2 ^ M * (1 + ‖x‖ ^ M) := by
    refine (add_pow_le zero_le_one (norm_nonneg x) M).trans ?_
    rw [one_pow]
    gcongr
    · norm_num
    · exact Nat.sub_le _ _
  calc _ ≤ ‖h x‖ * (|C| * (D * (2 ^ M * (1 + ‖x‖ ^ M)))) := by
        gcongr
        refine (b _).trans ?_
        gcongr
        · exact le_abs_self C
        · exact (hD x).trans (by gcongr)
    _ = _ := by ring

/-! ## A continuous functional commutes with a smearing over translations -/

open Band in
theorem ld_conv (e : E4) (h g : Test) : ∂_{e} (conv h g) = conv h (∂_{e} g) := by
  have g1 : (fun x : E4 => ⟪x, e⟫_ℝ).HasTemperateGrowth := by fun_prop
  have : 𝓕 (∂_{e} (conv h g)) = 𝓕 (conv h (∂_{e} g)) := by
    ext p
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    simp only [conv, SchwartzMap.fourier_convolution, GoT.smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply g1, SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply', SchwartzMap.fourier_lineDerivOp_eq, smul_eq_mul, real_smul]
    ring
  exact (FourierTransform.fourierCLE ℂ Test).injective this

theorem ild_conv {n : ℕ} (m : Fin n → E4) (h g : Test) :
    ∂^{m} (Band.conv h g) = Band.conv h (∂^{m} g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LineDeriv.iteratedLineDerivOp_succ_left, ih, ld_conv,
      LineDeriv.iteratedLineDerivOp_succ_left]

theorem conv_apply (h g : Test) (z : E4) : Band.conv h g z = ∫ x, h x * g (z - x) := by
  simp [Band.conv, SchwartzMap.convolution_apply, convolution]

/-- Bounded continuous multilinear forms. -/
abbrev Cmp (n : ℕ) : Type :=
  BoundedContinuousFunction E4 (ContinuousMultilinearMap ℝ (fun _ : Fin n => E4) ℂ)

/-- The Banach space that carries finitely many Schwartz seminorms. -/
def Car (S : Finset (ℕ × ℕ)) : Type := ∀ i : S, Cmp i.1.2

instance (S : Finset (ℕ × ℕ)) : NormedAddCommGroup (Car S) :=
  inferInstanceAs (NormedAddCommGroup (∀ i : S, Cmp i.1.2))

instance (S : Finset (ℕ × ℕ)) : NormedSpace ℂ (Car S) :=
  haveI (n : ℕ) : NormedSpace ℂ (Cmp n) := BoundedContinuousFunction.instNormedSpace
  Pi.normedSpace

instance (S : Finset (ℕ × ℕ)) : CompleteSpace (Car S) :=
  inferInstanceAs (CompleteSpace (∀ i : S, Cmp i.1.2))

theorem car_bound (i : ℕ × ℕ) (f : Test) (x : E4) :
    ‖((‖x‖ ^ i.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.2 f x‖ ≤ SchwartzMap.seminorm ℂ i.1 i.2 f := by
  rw [norm_smul, norm_real, norm_pow, norm_norm]
  exact SchwartzMap.le_seminorm ℂ i.1 i.2 f x

def car (S : Finset (ℕ × ℕ)) : Test →ₗ[ℂ] Car S where
  toFun f i := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 f x)
    ((continuous_ofReal.comp (continuous_norm.pow _)).smul
      ((f.smooth i.1.2).continuous_iteratedFDeriv le_rfl)) _ (car_bound i.1 f)
  map_add' f g := by
    funext i; ext1 x
    change ((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 (f + g : Test) x =
      ((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 f x +
      ((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 g x
    rw [← smul_add]
    congr 1
    exact iteratedFDeriv_add_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt
  map_smul' c f := by
    funext i; ext1 x
    change ((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 (c • f : Test) x =
      c • (((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 f x)
    rw [smul_comm c]
    congr 1
    exact iteratedFDeriv_const_smul_apply (f.smooth _).contDiffAt

theorem car_apply (S : Finset (ℕ × ℕ)) (f : Test) (i : S) (x : E4) (m : Fin i.1.2 → E4) :
    car S f i x m = ((‖x‖ ^ i.1.1 : ℝ) : ℂ) * ∂^{m} f x := by
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]; rfl

theorem car_le (S : Finset (ℕ × ℕ)) (f : Test) : ‖car S f‖ ≤ 1 * sn S f := by
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).mpr fun i => ?_
  refine (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).mpr fun x => ?_
  exact (car_bound i.1 f x).trans
    (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ E4 ℂ) (x := f) i.2)

theorem le_car (S : Finset (ℕ × ℕ)) (f : Test) : sn S f ≤ ‖car S f‖ := by
  refine Seminorm.finset_sup_apply_le (norm_nonneg _) fun i hi => ?_
  refine SchwartzMap.seminorm_le_bound ℂ i.1 i.2 _ (norm_nonneg _) fun x => ?_
  have a := norm_le_pi_norm (f := (car S f : ∀ i : S, Cmp i.1.2)) ⟨i, hi⟩
  have b := ((car S f) ⟨i, hi⟩).norm_coe_le_norm x
  refine le_trans (le_of_eq ?_) (b.trans a)
  change _ = ‖((‖x‖ ^ i.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.2 f x‖
  rw [norm_smul, norm_real, norm_pow, norm_norm]

/-- `∫ h(x) f(· - x) dx = h * f`, in the space of seminorms. -/
theorem car_conv (S : Finset (ℕ × ℕ)) (h g : Test) :
    ∫ x, h x • car S (tr x g) = car S (Band.conv h g) := by
  have I := int_tr (car S) S 1 (car_le S) h g
  funext i
  ext z m
  let ev : Car S →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun F => F i z m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (∏ j, ‖m j‖) fun F => by
        refine (ContinuousMultilinearMap.le_opNorm _ m).trans ?_
        rw [mul_comm]
        gcongr
        exact ((F i).norm_coe_le_norm z).trans (norm_le_pi_norm (f := (F : ∀ i : S, Cmp i.1.2)) i)
  have k := ev.integral_comp_comm I
  refine k.symm.trans ?_
  change ∫ x, h x • car S (tr x g) i z m = _
  simp only [car_apply]
  rw [ild_conv, conv_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have : ∂^{m} (tr x g) z = ∂^{m} g (z - x) := by
    rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, iter_tr,
      SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  simp only [this, smul_eq_mul]
  ring

/-- A functional with a Schwartz bound commutes with smearing over translations. -/
theorem smear_functional (L : Test →ₗ[ℂ] ℂ) (S : Finset (ℕ × ℕ)) (C : ℝ)
    (b : ∀ f, ‖L f‖ ≤ C * sn S f) (h g : Test) :
    ∫ x, h x * L (tr x g) = L (Band.conv h g) := by
  let S' := insert (0, 0) S
  have inj : Function.Injective (car S') := by
    refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    ext x
    have k : car S' f ⟨(0, 0), Finset.mem_insert_self _ _⟩ x 0 = 0 :=
      congrArg (fun F : Car S' => F ⟨(0, 0), Finset.mem_insert_self _ _⟩ x 0) hf
    rw [car_apply] at k
    simpa using k
  let e := LinearEquiv.ofInjective (car S') inj
  have b' (f : Test) : ‖L f‖ ≤ |C| * ‖car S' f‖ := by
    refine (b f).trans ?_
    gcongr
    · exact le_abs_self C
    · refine le_trans ?_ (le_car S' f)
      exact Finset.sup_mono (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.subset_insert _ _) f
  let ℓ₀ : NormedSpace.Dual ℂ (LinearMap.range (car S')) :=
    (L ∘ₗ e.symm.toLinearMap).mkContinuous |C| fun y => by
      obtain ⟨f, rfl⟩ := e.surjective y
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact b' f
  obtain ⟨ℓ, hℓ, -⟩ := exists_extension_norm_eq _ ℓ₀
  have k (f : Test) : ℓ (car S' f) = L f := by
    have := hℓ (e f)
    refine Eq.trans this ?_
    simp [ℓ₀]
  rw [← k, ← car_conv, ← ℓ.integral_comp_comm (int_tr (car S') S' 1 (car_le S') h g)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_smul, k, smul_eq_mul]




/-! ## The symbol of a product of tests -/

open Band PoincareRep

/-- The symbol of a product is the convolution of the symbols, so it lives on sums of momenta. -/
theorem symbol_mul_zero (g g₁ g₂ : Test) (e : ∀ x, g x = g₁ x * g₂ x) (p : E4)
    (z : ∀ q, symbol g₁ q * symbol g₂ (p - q) = 0) : symbol g p = 0 := by
  have inv (f : Test) (x : E4) : 𝓕⁻ f x = symbol f (freq.symm (-x)) := by
    rw [symbol_eq_fourier, ContinuousLinearEquiv.apply_symm_apply, SchwartzMap.fourierInv_coe,
      SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
  have c : 𝓕 (conv (𝓕⁻ g₁) (𝓕⁻ g₂)) = g := by
    ext x
    simp [conv, SchwartzMap.fourier_convolution, e]
  have c' : 𝓕⁻ g = conv (𝓕⁻ g₁) (𝓕⁻ g₂) := by
    rw [← c, FourierTransform.fourierInv_fourier_eq]
  have k : symbol g p = 𝓕⁻ g (-freq p) := by rw [inv, neg_neg, ContinuousLinearEquiv.symm_apply_apply]
  rw [k, c', conv_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have := z (freq.symm (-x))
  simp only [inv]
  rw [show -(-freq p - x) = freq p - -x by abel, map_sub, ContinuousLinearEquiv.symm_apply_apply]
  exact this

/-- `x ↦ f(-x)`. -/
def rf (f : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ : E4 ≃L[ℝ] E4) f

theorem rf_apply (f : Test) (x : E4) : rf f x = f (-x) := rfl

/-- The complex conjugate. -/
def cj (f : Test) : Test := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

theorem cj_apply (f : Test) (x : E4) : cj f x = conj (f x) := rfl

theorem symbol_rf (f : Test) (p : E4) : symbol (rf f) p = symbol f (-p) := by
  rw [symbol, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [rf_apply]

theorem symbol_cj (f : Test) (p : E4) : symbol (cj f) p = conj (symbol f (-p)) := by
  rw [symbol, symbol, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [cj_apply, map_mul, ← Complex.exp_conj, conj_I, conj_ofReal]
  congr 2
  simp only [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
  push_cast
  ring

theorem symbol_tr (f : Test) (s p : E4) (z : symbol f p = 0) : symbol (tr s f) p = 0 := by
  rw [symbol, ← integral_add_right_eq_self _ s]
  have e (x : E4) : tr s f (x + s) *
      cexp (I * (((x + s) 0 * p 0 - ∑ k : Fin 3, (x + s) k.succ * p k.succ : ℝ) : ℂ)) =
      f x * cexp (I * ((x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ : ℝ) : ℂ)) *
      cexp (I * ((s 0 * p 0 - ∑ k : Fin 3, s k.succ * p k.succ : ℝ) : ℂ)) := by
    rw [mul_assoc, ← Complex.exp_add, ← mul_add, ← ofReal_add]
    simp only [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, PiLp.add_apply, add_mul,
      Finset.sum_add_distrib]
    congr 4
    ring
  simp only [e]
  rw [integral_mul_const]
  change symbol f p * _ = 0
  rw [z, zero_mul]

/-- `z ↦ b(-z) conj b(s - z)`. -/
def ker (b : Test) (s : E4) : Test :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (rf b) (cj (tr s (rf b)))

theorem ker_apply (b : Test) (s z : E4) : ker b s z = b (-z) * conj (b (s - z)) := by
  change b (-z) * conj (b (-(z - s))) = _
  rw [neg_sub]

/-- Its symbol lives on the differences of points of the support. -/
theorem symbol_ker (b : Test) (s p : E4)
    (d : ∀ q r, symbol b q ≠ 0 → symbol b r ≠ 0 → p ≠ q - r) : symbol (ker b s) p = 0 := by
  refine symbol_mul_zero _ (rf b) (cj (tr s (rf b))) (fun x => rfl) p fun q => ?_
  by_contra n
  obtain ⟨n1, n2⟩ := mul_ne_zero_iff.mp n
  rw [symbol_rf] at n1
  have n3 : symbol b (p - q) ≠ 0 := fun z => n2 (by
    rw [symbol_cj, symbol_tr, map_zero]
    rw [symbol_rf, neg_neg, z])
  exact d _ _ n3 n1 (by abel)

/-! ## Support of the band -/

theorem cone_diff {E : ℝ} {p q : E4} (hp : p ∈ forwardCone ∩ {p | p 0 ≤ E})
    (hq : q ∈ forwardCone ∩ {p | p 0 ≤ E}) : ‖p - q‖ ^ 2 ≤ 5 * E ^ 2 := by
  obtain ⟨⟨p0, p1⟩, pE⟩ := hp
  obtain ⟨⟨q0, q1⟩, qE⟩ := hq
  have pE : p 0 ≤ E := pE
  have qE : q 0 ≤ E := qE
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [spaceSq, Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at *
  have a : p 0 ^ 2 ≤ E ^ 2 := by gcongr
  have b : q 0 ^ 2 ≤ E ^ 2 := by gcongr
  have c : (p 0 - q 0) ^ 2 ≤ E ^ 2 := by nlinarith
  nlinarith [sq_nonneg (p (Fin.succ 0) + q (Fin.succ 0)), sq_nonneg (p (Fin.succ 1) + q (Fin.succ 1)),
    sq_nonneg (p (Fin.succ 2) + q (Fin.succ 2))]

/-- A cutoff that fixes the band and has transfers of norm below `4E`. -/
theorem exists_band {E : ℝ} (hE : 0 < E) : ∃ b : Test,
    (∀ᶠ p in 𝓝ˢ (forwardCone ∩ {p | p 0 ≤ E}), symbol b p = 1) ∧
    ∀ q r, symbol b q ≠ 0 → symbol b r ≠ 0 → ‖q - r‖ < 4 * E := by
  obtain ⟨χ, -, h2, h3, -⟩ := exists_cutoff (isCompact_cone_le E)
    (W := Metric.thickening (E / 2) (forwardCone ∩ {p | p 0 ≤ E})) Metric.isOpen_thickening
    (Metric.self_subset_thickening (by positivity) _)
  refine ⟨ofSym χ, by rwa [symbol_ofSym], fun q r hq hr => ?_⟩
  rw [symbol_ofSym] at hq hr
  obtain ⟨q', kq, dq⟩ := Metric.mem_thickening_iff.mp (h2 (subset_tsupport _ hq))
  obtain ⟨r', kr, dr⟩ := Metric.mem_thickening_iff.mp (h2 (subset_tsupport _ hr))
  have a : ‖q' - r'‖ ≤ 3 * E := abs_le_of_sq_le_sq' (by
    nlinarith [cone_diff kq kr]) (by positivity) |>.2
  rw [dist_eq_norm] at dq dr
  have e : q - r = (q - q') + (q' - r') - (r - r') := by abel
  rw [e]
  linarith [norm_sub_le ((q - q') + (q' - r')) (r - r'), norm_add_le (q - q') (q' - r')]

/-! ## Matrix elements -/

section Main

variable {T : Theory} (h : Core T)

/-- The matrix element as a functional of the test. -/
def elt (V : T.L) (w v : T.U.smooth) : Test →ₗ[ℂ] ℂ where
  toFun f := ⟪(w : T.H), (T.field V f v : T.H)⟫_ℂ
  map_add' f g := by simp
  map_smul' c f := by simp

theorem elt_apply (V : T.L) (w v : T.U.smooth) (f : Test) :
    elt V w v f = ⟪(w : T.H), (T.field V f v : T.H)⟫_ℂ := rfl

include h in
theorem elt_move (V : T.L) (w v : T.U.smooth) (f : Test) (x : E4) :
    elt V (T.U.move (-x) w) (T.U.move (-x) v) f = elt V w v (tr x f) := by
  have e : T.U.move x (T.U.move (-x) v) = v := Subtype.ext (by
    change T.U.trans x (T.U.trans (-x) (v : T.H)) = v
    rw [← T.U.trans_add, add_neg_cancel, Move.trans_zero])
  have m := Move.move_field h V f x (T.U.move (-x) v)
  rw [e] at m
  rw [elt_apply, elt_apply, ← m]
  exact (Move.inner_trans T.U x _ _).symm

/-- The field on a fixed vector as a function of the test. -/
def vec (V : T.L) (v : T.U.smooth) : Test →ₗ[ℂ] T.H where
  toFun f := (T.field V f v : T.H)
  map_add' f g := by simp
  map_smul' c f := by simp

include h in
theorem vec_bound (V : T.L) (v : T.U.smooth) : ∃ (C : ℝ) (S : Finset (ℕ × ℕ)), ∀ f,
    ‖vec V v f‖ ≤ C * sn S f := by
  obtain ⟨N, hN⟩ := h.field_bound V
  obtain ⟨C, S, b⟩ := hN 0
  refine ⟨C * ‖(T.U.energy (0 + N) v : T.H)‖, S, fun f => ?_⟩
  have := b f v
  rw [show T.U.energy 0 = 1 from pow_zero _] at this
  exact this.trans (le_of_eq (by ring))

include h in
/-- `⟨w, φ_V(χ * f) v⟩ = ∫ χ(z) ⟨w, φ_V(f(· - z)) v⟩ dz`, for all smooth vectors. -/
theorem elt_conv (V : T.L) (w v : T.U.smooth) (χ f : Test) :
    ∫ z, χ z * elt V w v (tr z f) = elt V w v (conv χ f) := by
  obtain ⟨C, S, b⟩ := vec_bound h V v
  refine smear_functional _ S (‖(w : T.H)‖ * C) (fun f => ?_) χ f
  rw [mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (b f) (norm_nonneg _))

include h in
/-- Smears of the right vector. -/
theorem elt_right (V : T.L) (w v : T.U.smooth) (b f : Test) (hv : smear T.U b v = v) :
    elt V w v f = ∫ z, b (-z) * elt V w (T.U.move (-z) v) f := by
  have st (u : T.U.smooth) := h.field_star V f (cj f) (cj_apply f) u w
  rw [integral_neg_eq_self (fun z => b z * elt V w (T.U.move z v) f), elt_apply, st]
  conv_lhs => rw [← hv, smear_apply]
  rw [← integral_inner (T.U.smear_integrable b v)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [inner_smul_right, elt_apply, st]
  rfl

/-- Smears of the left vector. -/
theorem elt_left (V : T.L) (w v : T.U.smooth) (b f : Test) (hw : smear T.U b w = w) (z : E4) :
    elt V w v f = ∫ s, conj (b (s - z)) * elt V (T.U.move (s - z) w) v f := by
  rw [integral_sub_right_eq_self (fun s => conj (b s) * elt V (T.U.move s w) v f) z, elt_apply]
  conv_lhs => rw [← hw, smear_apply]
  rw [← inner_conj_symm, ← integral_inner (T.U.smear_integrable b w), ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [inner_smul_right, map_mul, inner_conj_symm]
  rfl

include h in
/-- The main formula: a matrix element between smeared vectors is an integral of matrix elements of
`φ_V(ker b s * f)`. -/
theorem elt_ker (V : T.L) (w v : T.U.smooth) (b f : Test) (hv : smear T.U b v = v)
    (hw : smear T.U b w = w) :
    elt V w v f = ∫ s, elt V (T.U.move s w) v (conv (ker b s) f) := by
  obtain ⟨C, S, bd⟩ := vec_bound h V v
  have mv (s z : E4) : T.U.move (s - z) w = T.U.move (-z) (T.U.move s w) := Subtype.ext (by
    change T.U.trans (s - z) (w : T.H) = T.U.trans (-z) (T.U.trans s (w : T.H))
    rw [← T.U.trans_add, neg_add_eq_sub])
  have e1 : elt V w v f = ∫ z, ∫ s, ker b s z * elt V (T.U.move s w) v (tr z f) := by
    rw [elt_right h V w v b f hv]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change b (-z) * _ = _
    rw [elt_left V w _ b f hw z, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change _ = ker b s z * _
    beta_reduce
    rw [ker_apply, mul_assoc, ← elt_move h, mv]
  have ct := cont_tr (vec V v) S C bd f
  have I : Integrable (Function.uncurry fun s z : E4 =>
      ker b s z * elt V (T.U.move s w) v (tr z f)) (volume.prod volume) := by
    have a := (int_tr (vec V v) S C bd (rf b) f).norm.convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) (b.integrable (μ := volume)).norm
    refine (a.mul_const ‖(w : T.H)‖).mono' ?_ (Eventually.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have c1 : Continuous fun x : E4 × E4 => ker b x.1 x.2 := by
        simp only [ker_apply]
        have := b.continuous
        exact (this.comp continuous_snd.neg).mul
          (Complex.continuous_conj.comp (this.comp (continuous_fst.sub continuous_snd)))
      exact c1.mul (((T.U.trans_continuous (w : T.H)).comp continuous_fst).inner
        (ct.comp continuous_snd))
    · obtain ⟨s, z⟩ := x
      change ‖ker b s z * ⟪T.U.trans s (w : T.H), vec V v (tr z f)⟫_ℂ‖ ≤
        ‖b (-z) • vec V v (tr z f)‖ * ‖b (s - z)‖ * ‖(w : T.H)‖
      have n := norm_inner_le_norm (𝕜 := ℂ) (T.U.trans s (w : T.H)) (vec V v (tr z f))
      rw [LinearIsometryEquiv.norm_map] at n
      rw [ker_apply, norm_mul, norm_mul, RCLike.norm_conj, norm_smul]
      calc _ ≤ ‖b (-z)‖ * ‖b (s - z)‖ * (‖(w : T.H)‖ * ‖vec V v (tr z f)‖) := by gcongr
        _ = _ := by ring
  rw [e1, ← integral_integral_swap I]
  exact integral_congr_ae (Eventually.of_forall fun s => elt_conv h V _ v (ker b s) f)

end Main

end GoT.TransferSupport

open GoT GoT.TransferSupport GoT.Band in
/-- The bands are fixed by a smear whose transfers have norm below `4E`, so only the symbol there
matters. -/
theorem GoT.Proof.TransferSupport : GoT.Stmt.LowEnergy → GoT.Stmt.TransferSupport := by
  intro _ T h V f E hE hf v w hv hw
  obtain ⟨b, b1, bd⟩ := exists_band hE
  have fix (u : T.H) (hu : u ∈ T.U.low E) : smear T.U b u = u :=
    smear_low_eq_self T.U isClosed_forwardCone subset_rfl h.spectrum hu b b1
  have k := elt_ker h V w v b f (fix v hv) (fix w hw)
  have z (s : E4) : conv (ker b s) f = 0 := by
    refine symbol_inj (funext fun p => ?_)
    rw [symbol_conv]
    have z0 : PoincareRep.symbol (0 : Test) p = 0 := by simp [PoincareRep.symbol]
    rw [z0]
    by_cases hp : ‖p‖ ≤ 4 * E
    · rw [hf p hp, mul_zero]
    · rw [symbol_ker b s p fun q r hq hr e => hp (e ▸ (bd q r hq hr).le), zero_mul]
  simp only [z, map_zero, integral_zero] at k
  exact k
