import XuGap.TensorGap
import XuGap.ChargeSpectrum
import XuGap.ScaledField
import XuGap.BandColumns

/-!
# Strict smallness of the compressed real tensor

Xu, arXiv:2612.20720v2, Appendix D.3 and (7.3).
The energy parameter below is physical. In units H/E the cutoff K is
the physical cutoff K*E. All limits in E are full right-hand limits.
-/

noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped SchwartzMap InnerProductSpace ComplexConjugate ContDiff ENat FourierTransform
namespace XuGap

local notation "Op" H:max => H →L[ℂ] H
local notation "Test" => SchwartzMap Momentum ℂ
local notation "low" => 𝓝[>] (0 : ℝ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Join the eventual bound of D2 to the original
energy bound. In particular the transition need not occur at energy one. -/
theorem D6.growth {D : ι → ℝ → Op H} {m : ℕ} {M : ℝ}
    (poly : ∀ i x, 0 < x → ‖D i x‖ ≤ M * (1+x)^m)
    (big : magnitude D =O[low] (fun E => E^5)) :
    ∃ C, ∀ i, FieldGrowth (D i) 5 C m := by
  obtain ⟨B,hB⟩ := isBigO_iff.mp big
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hB
  let C := max (max |M| B) (|M| * 2^m / a^5)
  have hM : |M| ≤ C := (le_max_left _ B).trans (le_max_left _ _)
  have hC : 0 ≤ C := (abs_nonneg _).trans hM
  refine ⟨C,fun i => ⟨by norm_num,hC,?_,?_⟩⟩
  · intro x hx hx1
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    by_cases hxa : x ≤ a
    · have ht : ‖magnitude D x‖ ≤ B * ‖x^5‖ := h (show x ∈ Ioc 0 a from ⟨hx,hxa⟩)
      rw [Real.norm_of_nonneg (magnitude_nonneg D x),
        Real.norm_of_nonneg (by positivity : 0 ≤ x^5)] at ht
      exact ((le_magnitude D x i).trans ht).trans
        (mul_le_mul_of_nonneg_right ((le_max_right |M| B).trans (le_max_left _ _)) (by positivity))
    · have hs : |M| * 2^m ≤ C * a^5 :=
        (div_le_iff₀ (pow_pos ha 5)).mp (le_max_right _ _)
      refine (poly i x hx).trans (le_trans ?_ (hs.trans ?_))
      · exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity)
          (by linarith : 1+x ≤ 2) _) (by positivity) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (le_of_not_ge hxa) _) hC
  · intro x hx
    exact (poly i x (by linarith)).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans hM) (pow_nonneg (by linarith) _))

open D6

/-- The two-sided compression in the new units, with no energy-dependent
change of Hilbert space. -/
def D6.scaled (D : ℝ → Op H) (E K : ℝ) : Op H :=
  (↑((E^5)⁻¹) : ℂ) • D (K*E)

variable {D : ℝ → Op H} {Ω : H} {m : ℕ} {C : ℝ}

theorem D6.scaled_bound (w : FieldGrowth D 5 C m) {E K : ℝ} (he : E ∈ Ioc (0:ℝ) 1)
    (hk : 0 < K) : ‖scaled D E K‖ ≤ C * (1+K)^(5+m) := by
  have hr : 1 ≤ E⁻¹ := (one_le_inv₀ he.1).mpr he.2
  simpa only [scaled, div_inv_eq_mul, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, inv_pow] using w.scaled (p := 5) (by norm_num) hr hk

theorem D6.scaled_vacuum (small : (fun x => D x Ω) =o[low] (fun x => x^5))
    {K : ℝ} (hk : 0 < K) :
    Tendsto (fun E => scaled D E K Ω) low (𝓝 0) := by
  have hK : Tendsto (fun E : ℝ => K*E) low low := by
    apply tendsto_nhdsWithin_iff.mpr
    have h : Tendsto (fun E : ℝ => E) low (𝓝 0) := nhdsWithin_le_nhds
    refine ⟨by simpa using h.const_mul K,?_⟩
    filter_upwards [self_mem_nhdsWithin] with E he
    exact mul_pos hk he
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hb := hK.eventually (isLittleO_iff.mp small
    (show 0 < ε / 2 / K^5 by positivity))
  filter_upwards [hb, self_mem_nhdsWithin] with E h he
  change 0 < E at he
  change ‖D (K*E) Ω‖ ≤ ε / 2 / K^5 * ‖(K*E)^5‖ at h
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (K*E)^5), mul_pow,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity : K^5 ≠ 0)] at h
  rw [dist_zero_right, scaled, ContinuousLinearMap.smul_apply, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (E^5)⁻¹),
    inv_mul_lt_iff₀ (by positivity : 0 < E^5), mul_comm (E^5)]
  exact h.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (by positivity))

variable [CompleteSpace H]
local notation "vol" => (volume : Measure Momentum)
local notation "adj" => ContinuousLinearMap.adjoint

/-- Both numerical hypotheses for the D4 column theorem, including
the adjoint and a single polynomial order before choosing the test. -/
theorem D6.column_data (w : FieldGrowth D 5 C m)
    (real : ∀ᶠ x in low, adj (D x) = D x)
    (small : (fun x => D x Ω) =o[low] (fun x => x^5)) :
    (∀ E ∈ Ioc (0:ℝ) 1, ∀ j : ℕ,
      ‖scaled D E (1+j)‖ ≤ C * (1+(1+(j:ℝ)))^(5+m)) ∧
    (∀ j : ℕ, Tendsto (fun E => adj (scaled D E (1+j)) Ω) low (𝓝 0)) := by
  refine ⟨fun _ he _ => scaled_bound w he (by positivity),?_⟩
  intro j
  have hv : (fun x => adj (D x) Ω) =o[low] (fun x => x^5) := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [real,isLittleO_iff.mp small hε] with x hr hs
    rwa [hr]
  have h := scaled_vacuum (D := fun x => adj (D x)) hv (by positivity : 0 < 1+(j:ℝ))
  apply h.congr'
  filter_upwards with E
  simp only [scaled,map_smulₛₗ,Complex.conj_ofReal]

/-! ## Resolving the whole right column

A unit band with index zero includes the endpoints 0 and 1. Subsequent
bands can be taken open on the left. The generators are the bounded
extensions from XuGap.UnitBlocks. We need strong exhaustion only. -/

/-- A realization of the smeared right column in the scaled units.
The two functions under the integral are projected translations.
The direction v is fixed across the family. -/
def D6.Column (D : ℝ → Op H) (Ω : H) (S : ℝ → Test →ₗ[ℂ] Op H) : Prop :=
  ∃ v : Momentum, ∀ᶠ E in low, ∃ W : ℕ → Test → Op H,
    (∀ f x, Tendsto (fun n => ∑ j ∈ Finset.range n, W j f x) atTop (𝓝 (S E f x))) ∧
    ∀ j : ℕ, ∃ (L R : Momentum → Op H) (A B : Op H),
      UnitInterval A j ∧ UnitInterval B 0 ∧ Continuous L ∧ Continuous R ∧
      (∀ x, ‖L x‖ ≤ 1) ∧ (∀ x, ‖R x‖ ≤ 1) ∧ (∀ x, R x Ω = Ω) ∧
      (∀ x, HasLineDerivAt ℝ L (Complex.I • (A * L x)) x v) ∧
      (∀ x, HasLineDerivAt ℝ R (-Complex.I • (R x * B)) x v) ∧
      ∀ f : Test, W j f =
        ∫ x, f x • (L x * scaled D E (1+j) * R x)

private theorem select_blocks {α β : Type*} [Nonempty β] {l : Filter α} {p : α → β → Prop}
    (h : ∀ᶠ x in l, ∃ y, p x y) : ∃ f : α → β, ∀ᶠ x in l, p x (f x) :=
  ⟨fun x => Classical.epsilon (p x),h.mono fun _ hx => Classical.epsilon_spec hx⟩

private theorem weights : Summable (fun j : ℕ => 1 / (1+(j:ℝ))^2) := by
  refine summable_of_sum_range_le (c := 2) (fun _ => by positivity) ?_
  intro n
  refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => band_telescope i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i : ℕ => 1 / (1+(i:ℝ)))]
  simpa using (mul_le_mul_of_nonneg_left
    (sub_le_self (1:ℝ) (by positivity : 0 ≤ 1 / (1+(n:ℝ)))) (by norm_num : (0:ℝ) ≤ 2))

variable {S : ℝ → Test →ₗ[ℂ] Op H}

/-- The same summable majorant works at every small energy. At each
fixed output band, the vacuum estimate uses only that band's cutoff. -/
theorem D6.column_bounds (w : FieldGrowth D 5 C m) (col : Column D Ω S) :
    ∃ (q : Test → ℝ) (W : ℝ → ℕ → Test → Op H),
    Continuous q ∧ q 0 = 0 ∧ (∀ f, 0 ≤ q f) ∧ ∀ᶠ E in low,
    (∀ f x, Tendsto (fun n => ∑ j ∈ Finset.range n, W E j f x) atTop (𝓝 (S E f x))) ∧
    ∀ j : ℕ, ∀ f : Test, ‖W E j f‖ ≤ q f * (1 / (1+(j:ℝ))^2) ∧
      ‖W E j f Ω‖ ≤ (∫ x, ‖f x‖) * ‖scaled D E (1+j) Ω‖ := by
  obtain ⟨v,hv⟩ := col
  obtain ⟨W,h⟩ := select_blocks hv
  let N := 5 + m + 2
  let F := (3:ℝ)^N * weightIntegral vol * (C * 2^(5+m))
  have hF : 0 ≤ F := by
    have := w.constant
    have := weightIntegral_nonneg vol
    unfold F
    positivity
  refine ⟨fun f => F * blockTest vol v N f,W,
    continuous_const.mul (blockTest_continuous vol v N),by simp,
    fun f => mul_nonneg hF (apply_nonneg _ _),?_⟩
  filter_upwards [h,Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with E he hE
  refine ⟨he.1,?_⟩
  intro j f
  obtain ⟨L,R,A,B,hA,hB,cl,cr,hl,hr,fixes,dl,dr,form⟩ := he.2 j
  rw [form]
  constructor
  · have b := FieldGrowth.unit_blocks vol w (p := 5) (by norm_num)
      ((one_le_inv₀ hE.1).mpr hE.2) j 0 f N v L R A B hA (by simpa using hB)
      cl cr hl hr dl dr
    simp only [Nat.cast_zero, add_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
      div_inv_eq_mul, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, inv_pow] at b
    refine b.trans (le_of_eq ?_)
    change F * (1+(j:ℝ))^(5+m) / (1+(j:ℝ))^(5+m+2) * blockTest vol v N f = _
    rw [pow_add (1+(j:ℝ)) (5+m) 2]
    field_simp
    ring
  · have hi := smear_integrable vol f ((cl.mul continuous_const).mul cr)
      (fun x => block_norm (L x) (scaled D E (1+j)) (R x) (hl x) (hr x))
    rw [ContinuousLinearMap.integral_apply hi]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, fixes]
    apply convolution_L1 vol f f.integrable
    intro x
    simpa only [one_mul] using (L x).le_of_opNorm_le (hl x) (scaled D E (1+j) Ω)

/-- One continuous control function, chosen before the support or accuracy. -/
theorem D6.uniform_column (w : FieldGrowth D 5 C m) (col : Column D Ω S) :
    ∃ q : Test → ℝ, Continuous q ∧ q 0 = 0 ∧
      ∀ᶠ E in low, ∀ f : Test, ‖S E f‖ ≤ q f := by
  obtain ⟨q,W,cq,z,nq,h⟩ := column_bounds w col
  refine ⟨fun f => 2 * q f,continuous_const.mul cq,by simp [z],?_⟩
  filter_upwards [h] with E he
  intro f
  apply (S E f).opNorm_le_bound (mul_nonneg (by norm_num) (nq f))
  intro x
  exact le_of_tendsto (he.1 f x).norm (Eventually.of_forall fun n =>
    column_sum_bound (B := fun j => W E j f) (nq f) (fun j => (he.2 j f).1) x n)

/-- No uniform little-o over unbounded K. The summable tail may depend
on the fixed test, including its potentially large derivatives. -/
theorem D6.column_vacuum (w : FieldGrowth D 5 C m) (col : Column D Ω S)
    (small : (fun x => D x Ω) =o[low] (fun x => x^5)) (f : Test) :
    Tendsto (fun E => S E f Ω) low (𝓝 0) := by
  obtain ⟨q,W,_,_,_,h⟩ := column_bounds w col
  let b := fun j : ℕ => (q f * ‖Ω‖) * (1 / (1+(j:ℝ))^2)
  let a := fun (E : ℝ) (j : ℕ) => W E j f Ω
  have hs : Summable b := weights.mul_left _
  have hb : ∀ᶠ E in low, ∀ j, ‖a E j‖ ≤ b j := by
    filter_upwards [h] with E he
    intro j
    exact ((W E j f).le_opNorm Ω).trans ((mul_le_mul_of_nonneg_right
      (he.2 j f).1 (norm_nonneg _)).trans_eq (mul_right_comm _ _ _))
  have ht (j : ℕ) : Tendsto (fun E => a E j) low (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have t := (scaled_vacuum small (by positivity : 0 < 1+(j:ℝ))).norm.const_mul
      (∫ x, ‖f x‖)
    rw [norm_zero,mul_zero] at t
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (h.mono fun _ he => (he.2 j f).2) t
  have t := tendsto_tsum_of_dominated_convergence (f := a) (g := fun _ => (0:H)) hs ht hb
  rw [tsum_zero] at t
  apply t.congr'
  filter_upwards [h,hb] with E he hE
  have hn := hs.of_nonneg_of_le (fun j => norm_nonneg (a E j)) hE
  exact ((hasSum_iff_tendsto_nat_of_summable_norm hn).mpr (he.1 f Ω)).tsum_eq

/-! ## Short tests

Only the double compression uses a bounded transfer window. The
single-input column can have arbitrarily large positive transfers. -/

/-- The two sides of a finite spectral approximation have already been
multiplied out. The weights act on the chosen input vector. No uniformity
of the mesh in E, the vector, or the Schwartz test is needed. -/
def D6.Window (P D : ℝ → Op H) (S : ℝ → Test →ₗ[ℂ] Op H) : Prop :=
  ∀ᶠ E in low, ∀ f : Test, ∀ x : H,
    ∃ (n : ℕ → ℕ) (a : ℕ → ℕ → H) (k : ℕ → ℕ → Momentum),
      (∀ r j, j < n r → ‖k r j‖ ≤ (2*Real.pi)⁻¹ * 4) ∧
      Tendsto (fun r => ∑ j ∈ Finset.range (n r), a r j) atTop (𝓝 (scaled D E 1 x)) ∧
      Tendsto (fun r => ∑ j ∈ Finset.range (n r), 𝓕 (⇑f) (k r j) • a r j)
        atTop (𝓝 (P E (S E f x)))

variable {P : ℝ → Op H}

omit [CompleteSpace H] in
/-- Recover the window from a joint spectral mesh in physical momentum.
The second sum has the field normalization undone. The sign and 2π
convert the positive translation phase to Mathlib Fourier coordinates. -/
theorem D6.physical_window
    (mesh : ∀ᶠ E in low, ∀ f : Test, ∀ x : H,
      ∃ (n : ℕ → ℕ) (a : ℕ → ℕ → H) (p q : ℕ → ℕ → Momentum),
        (∀ r j, j < n r → ‖p r j‖ ≤ 2*E ∧ ‖q r j‖ ≤ 2*E) ∧
        Tendsto (fun r => ∑ j ∈ Finset.range (n r), a r j) atTop (𝓝 (D E x)) ∧
        Tendsto (fun r => ∑ j ∈ Finset.range (n r),
          𝓕 (⇑f) ((-(2*Real.pi)⁻¹) • (E⁻¹ • (p r j - q r j))) • a r j)
          atTop (𝓝 ((↑(E^5) : ℂ) • P E (S E f x)))) :
    Window P D S := by
  filter_upwards [mesh,self_mem_nhdsWithin] with E h he
  change 0 < E at he
  intro f x
  obtain ⟨n,a,p,q,hk,hp,ht⟩ := h f x
  let c := (↑((E^5)⁻¹) : ℂ)
  refine ⟨n,fun r j => c • a r j,
    fun r j => (-(2*Real.pi)⁻¹) • (E⁻¹ • (p r j - q r j)),?_,?_,?_⟩
  · intro r j hj
    obtain ⟨u,v⟩ := hk r j hj
    have hdiff : ‖p r j - q r j‖ ≤ E * 4 := (norm_sub_le _ _).trans (by linarith)
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ (2*Real.pi)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),inv_mul_le_iff₀ he]
    exact hdiff
  · simpa only [scaled,one_mul,ContinuousLinearMap.smul_apply,Finset.smul_sum,c]
      using hp.const_smul c
  · have ht' := ht.const_smul c
    have idc : c * (↑(E^5) : ℂ) = 1 := by
      unfold c
      rw [← Complex.ofReal_mul,inv_mul_cancel₀ (by positivity),Complex.ofReal_one]
    rw [smul_smul,idc,one_smul] at ht'
    apply ht'.congr'
    filter_upwards with r
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)

omit [CompleteSpace H] in
/-- Construct a fixed plateau before choosing the target accuracy. -/
theorem D6.plateau (h : Window P D S) :
    ∃ g : Test, ∀ᶠ E in low, P E * S E g = scaled D E 1 := by
  let b : ContDiffBump (0 : Momentum) := ⟨(2*Real.pi)⁻¹ * 4,
    (2*Real.pi)⁻¹ * 4 + 1,by positivity,by linarith⟩
  let p : Test := compactSchwartz (f := fun x => (b x : ℂ))
    (Complex.ofRealCLM.contDiff.comp (b.contDiff (n := ⊤)))
    (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp))
  let g := (SchwartzMap.fourierTransformCLE ℂ).symm p
  have hg (k : Momentum) (hk : ‖k‖ ≤ (2*Real.pi)⁻¹ * 4) : 𝓕 (⇑g) k = 1 := by
    rw [← SchwartzMap.fourierTransformCLE_apply ℂ]
    change (SchwartzMap.fourierTransformCLE ℂ) ((SchwartzMap.fourierTransformCLE ℂ).symm p) k = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change (b k : ℂ) = 1
    rw [b.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact hk)]
    norm_num
  refine ⟨g,?_⟩
  filter_upwards [h] with E hE
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨n,a,k,hk,hp,ht⟩ := hE g x
  refine tendsto_nhds_unique (ht.congr' ?_) hp
  filter_upwards with r
  apply Finset.sum_congr rfl
  intro j hj
  rw [hg _ (hk r j (Finset.mem_range.mp hj)),one_smul]

/-- The D4 interface. The second summand can be any Schwartz test
whose transfer misses the column, e.g. a compact Fourier test off
the translated cone. Its adjoint need not be invisible. -/
def D6.Density (S : ℝ → Test →ₗ[ℂ] Op H) : Prop :=
  ∀ η : ℝ, 0 < η → Dense {u : Test | ∃ f h : Test,
    tsupport (⇑f) ⊆ Metric.ball 0 η ∧ (∀ᶠ E in low, S E h = 0) ∧ u = f + h}

omit [CompleteSpace H] in
/-- D4 gives density with compact Fourier support away from the
translated cone K. On a right column the spectral sums have no upper
cutoff in K. Their frequencies are in the positive-phase convention. -/
theorem D6.density_of_cone (K : Set Momentum)
    (density : ∀ η : ℝ, 0 < η → Dense {u : Test | ∃ f h : Test,
      tsupport (⇑f) ⊆ Metric.ball 0 η ∧
      (HasCompactSupport (𝓕 (⇑h)) ∧ ∀ k ∈ K,
        (-(2*Real.pi)⁻¹) • k ∉ tsupport (𝓕 (⇑h))) ∧ u = f + h})
    (mesh : ∀ᶠ E in low, ∀ f : Test, ∀ x : H,
      ∃ (n : ℕ → ℕ) (a : ℕ → ℕ → H) (k : ℕ → ℕ → Momentum),
        (∀ r j, j < n r → k r j ∈ K) ∧
        Tendsto (fun r => ∑ j ∈ Finset.range (n r),
          𝓕 (⇑f) ((-(2*Real.pi)⁻¹) • k r j) • a r j) atTop (𝓝 (S E f x))) :
    Density S := by
  intro η hη y
  refine closure_mono ?_ (density η hη y)
  rintro _ ⟨f,h,hf,⟨_,hh⟩,rfl⟩
  refine ⟨f,h,hf,?_,rfl⟩
  filter_upwards [mesh] with E hm
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨n,a,k,hk,ht⟩ := hm h x
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards with r
  symm
  apply Finset.sum_eq_zero
  intro j hj
  have hz : 𝓕 (⇑h) ((-(2*Real.pi)⁻¹) • k r j) = 0 := by
    by_contra hu
    exact hh _ (hk r j (Finset.mem_range.mp hj)) (subset_closure hu)
  rw [hz,zero_smul]

omit [CompleteSpace H] in
theorem D6.short_test (d : Density S) {q : Test → ℝ} (cq : Continuous q) (z : q 0 = 0)
    (bound : ∀ᶠ E in low, ∀ f : Test, ‖S E f‖ ≤ q f)
    (g : Test) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ f : Test, tsupport (⇑f) ⊆ Metric.ball 0 η ∧
      ∀ᶠ E in low, ‖S E g - S E f‖ ≤ ε ∧ ‖S E f‖ ≤ q g + ε := by
  have o : IsOpen {u : Test | q (g-u) < ε} :=
    isOpen_lt (cq.comp (continuous_const.sub continuous_id)) continuous_const
  obtain ⟨_,hu,f,h,hf,hh,rfl⟩ := mem_closure_iff.mp (d η hη g) _ o
    (by change q (g-g) < ε; simpa [z] using hε)
  refine ⟨f,hf,?_⟩
  filter_upwards [bound,hh] with E hb he
  have h1 := (hb (g-(f+h))).trans (le_of_lt hu)
  rw [map_sub,map_add,he,add_zero] at h1
  have h2 := norm_sub_norm_le (S E f) (S E g)
  rw [norm_sub_rev] at h2
  exact ⟨h1,by linarith [hb g]⟩

/-- Conjugation is taken *after* choosing the compact test. -/
def D6.reflected (f : Test) {η : ℝ} (hf : tsupport (⇑f) ⊆ Metric.ball 0 η) : Test :=
  let h : HasCompactSupport (⇑f) := (isCompact_closedBall (0:Momentum) η).of_isClosed_subset
    (isClosed_tsupport _) (hf.trans Metric.ball_subset_closedBall)
  compactSchwartz (f := Complex.conjCLE ∘ f)
    (Complex.conjCLE.contDiff.comp f.smooth') (h.comp_left (map_zero _))

theorem D6.reflected_apply (f : Test) {η : ℝ} (hf : tsupport (⇑f) ⊆ Metric.ball 0 η)
    (x : Momentum) : reflected f hf x = conj (f x) := rfl

/-- The strict estimate for the adjoint needs reality only near zero. -/
theorem D6.adjoint_vacuum (w : FieldGrowth D 5 C m)
    (col : Column (fun x => adj (D x)) Ω S)
    (real : ∀ᶠ x in low, adj (D x) = D x)
    (small : (fun x => D x Ω) =o[low] (fun x => x^5)) (f : Test) :
    Tendsto (fun E => S E f Ω) low (𝓝 0) := by
  have wg : FieldGrowth (fun x => adj (D x)) 5 C m := by
    refine ⟨w.nonneg,w.constant,?_,?_⟩
    · intro x hx h1
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact w.low x hx h1
    · intro x hx
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact w.high x hx
  refine column_vacuum wg col ?_ f
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [real,isLittleO_iff.mp small hε] with x hr hs
  rwa [hr]

/-! ## The local step at a fixed physical radius

Loc r is the even local algebra in a double cone of physical radius r.
For an approximant A only the output product A A* must be even. -/

variable {Loc : ℝ → (Op H) → Prop} {V : ℝ → Test →ₗ[ℂ] Op H}

/-- D3 restricted to orthogonal projections. The order of the quantifiers includes
radii growing as 1/E. -/
def D6.Measurement (P : ℝ → Op H) (Ω : H) (Loc : ℝ → (Op H) → Prop) (C : ℝ) : Prop :=
  ∀ᶠ E in low, ∀ r : ℝ, 0 < r → E*r ≤ 1 → ∀ L, Loc r L → adj L = L → L * L = L → ‖L‖ ≤ 1 →
    ‖P E * (L - ⟪Ω,L Ω⟫_ℂ • (1 : Op H)) * P E‖ ≤ C * (E*r)

/-- D5, output spectral projection of a bounded operator. There is
no reference to the energy cutoff or to any unbounded field here. -/
def D6.Cutoff (Ω : H) (Loc : ℝ → (Op H) → Prop) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ A : Op H, Loc r (A * adj A) →
    ∀ s : ℝ, 0 < s → ∃ L : Op H, Loc r L ∧ adj L = L ∧ L * L = L ∧ ‖L‖ ≤ 1 ∧
      ‖L Ω‖^2 ≤ ‖adj A Ω‖^2 / s ∧ ‖(1-L)*A‖ ≤ Real.sqrt s

/-- D5, simultaneous graph approximation on just one band input and
the vacuum. The approximant is allowed to depend on both the accuracy
and the input. The fixed enlargement factor b absorbs the cone geometry. -/
def D6.Approximation (P : ℝ → Op H) (Ω : H) (Loc : ℝ → (Op H) → Prop)
    (S V : ℝ → Test →ₗ[ℂ] Op H) (b : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ (f : Test) (hf : tsupport (⇑f) ⊆ Metric.ball 0 η),
    ∀ᶠ E in low, ∀ x : H, ∀ a : ℝ, 0 < a → ∃ A : Op H,
      Loc (b*η/E) (A * adj A) ∧ ‖S E f x - A (P E x)‖ ≤ a ∧
      ‖adj A Ω - V E (reflected f hf) Ω‖ ≤ a

/-- Insert the adjoint-vacuum readout into the raw D5 approximation.
The readout is needed only eventually for each fixed compact test. -/
theorem D6.approximation_of_dual {b : ℝ}
    (W : ∀ (η : ℝ) (f : Test), tsupport (⇑f) ⊆ Metric.ball 0 η → ℝ → H)
    (read : ∀ η : ℝ, 0 < η → ∀ (f : Test) (hf : tsupport (⇑f) ⊆ Metric.ball 0 η)
      (h : Test), (∀ z, h z = conj (f z)) → ∀ᶠ E in low, W η f hf E = V E h Ω)
    (graph : ∀ η : ℝ, 0 < η → ∀ (f : Test) (hf : tsupport (⇑f) ⊆ Metric.ball 0 η),
      ∀ᶠ E in low, ∀ x : H, ∀ a : ℝ, 0 < a → ∃ A : Op H,
        Loc (b*η/E) (A * adj A) ∧ ‖S E f x - A (P E x)‖ ≤ a ∧
        ‖adj A Ω - W η f hf E‖ ≤ a) :
    Approximation P Ω Loc S V b := by
  intro η hη f hf
  filter_upwards [graph η hη f hf,read η hη f hf _ (reflected_apply f hf)] with E h eq
  rwa [← eq]

variable {U : Submodule ℂ H} {G : Module.End ℂ U}

/-! ## Physical tests

Writing y = E x gives E⁴ from the four-dimensional volume and E⁻⁵
from the field. The normalized test is therefore E⁻¹ f(E x).
The following adapter starts with the local approximation at a single
physical radius, with no energy parameter in that approximation. -/

theorem D6.test_scale {E η : ℝ} (he : 0 < E) (f : Test)
    (hf : tsupport (⇑f) ⊆ Metric.ball 0 η) :
    ∃ g : Test, tsupport (⇑g) ⊆ Metric.ball 0 (η/E) ∧
      ∀ x, g x = Complex.ofReal ((E^5)⁻¹ * E^4) * f (E • x) := by
  let φ : Momentum → ℂ := fun x => (↑(E⁻¹) : ℂ) * f (E • x)
  have hs : ContDiff ℝ ∞ φ := contDiff_const.mul
    (f.smooth'.comp (contDiff_const.smul contDiff_id))
  have hsub : tsupport φ ⊆ (fun x : Momentum => E • x) ⁻¹' tsupport (⇑f) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_const.smul continuous_id))
    intro x hx
    apply subset_closure
    change f (E • x) ≠ 0
    exact fun h => hx (by simp [φ,h])
  have ht : tsupport φ ⊆ Metric.ball 0 (η/E) := by
    intro x hx
    have hz : E • x ∈ Metric.ball 0 η := hf (hsub hx)
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg he.le] at hz
    rwa [Metric.mem_ball,dist_zero_right,lt_div_iff₀ he,mul_comm]
  have hc : HasCompactSupport φ := (isCompact_closedBall (0:Momentum) (η/E)).of_isClosed_subset
    (isClosed_tsupport _) (ht.trans Metric.ball_subset_closedBall)
  refine ⟨compactSchwartz hs hc,ht,?_⟩
  intro x
  rw [show (E^5)⁻¹ * E^4 = E⁻¹ by field_simp; ring]
  rfl

theorem D6.physical_approximation (r : EnergyCut G P) (Ω₀ : U) (hΩ₀ : (Ω₀:H) = Ω)
    {b : ℝ} (F J : Test → Module.End ℂ U)
    (graph : ∀ ρ : ℝ, 0 < ρ → ∀ g : Test, tsupport (⇑g) ⊆ Metric.ball 0 ρ →
      ∀ y : U, ∀ a : ℝ, 0 < a → ∃ A : Op H, Loc (b*ρ) (A * adj A) ∧
      ‖(F g y : H) - A y‖ ≤ a ∧ ‖adj A Ω₀ - (J g Ω₀ : H)‖ ≤ a)
    (read : ∀ᶠ E in low, ∀ (hE : 0 < E) (f h g : Test),
      (∀ z, h z = conj (f z)) →
      (∀ z, g z = Complex.ofReal ((E^5)⁻¹ * E^4) * f (E • z)) →
      HasCompactSupport (⇑g) →
      (∀ x, S E f x = (F g ⟨P E x,r.domain E hE.le x⟩ : H)) ∧
        V E h Ω = (J g Ω₀ : H)) :
    Approximation P Ω Loc S V b := by
  intro η hη f hf
  filter_upwards [read,self_mem_nhdsWithin] with E h he
  change 0 < E at he
  obtain ⟨g,hg,eq⟩ := test_scale he f hf
  have hc : HasCompactSupport (⇑g) := (isCompact_closedBall (0:Momentum) (η/E)).of_isClosed_subset
    (isClosed_tsupport _) (hg.trans Metric.ball_subset_closedBall)
  obtain ⟨hfwd,hdual⟩ := h he f _ g (reflected_apply f hf) eq hc
  intro x a ha
  obtain ⟨A,loc,h₁,h₂⟩ := graph (η/E) (div_pos hη he) g hg ⟨P E x,r.domain E he.le x⟩ a ha
  rw [← mul_div_assoc] at loc
  rw [hΩ₀] at h₂
  exact ⟨A,loc,by rw [hfwd]; exact h₁,by rw [hdual]; exact h₂⟩

/-- Convert the local expectation estimate into a one-sided operator bound. -/
theorem D6.projection_bound {Q L : Op H} {u : ℝ} (hn : ‖Q‖ ≤ 1)
    (hq : adj Q = Q) (iq : Q * Q = Q) (hl : adj L = L) (il : L * L = L)
    (h : ‖Q * (L - ⟪Ω,L Ω⟫_ℂ • (1 : Op H)) * Q‖ ≤ u) :
    ‖Q * L‖^2 ≤ u + ‖L Ω‖^2 := by
  have ha : adj (L * Q) = Q * L := by
    change adj (L.comp Q) = _
    rw [ContinuousLinearMap.adjoint_comp,hq,hl]
    rfl
  have hn' : ‖adj (L * Q) * (L * Q)‖ = ‖L * Q‖ * ‖L * Q‖ :=
    ContinuousLinearMap.norm_adjoint_comp_self _
  have hnorm : ‖Q*L‖ = ‖L*Q‖ := ha ▸ ContinuousLinearMap.adjoint.norm_map (L * Q)
  rw [ha,← mul_assoc,mul_assoc Q L L,il,← hnorm,← sq] at hn'
  have hw : ⟪Ω,L Ω⟫_ℂ = ⟪L Ω,L Ω⟫_ℂ := by
    have ht : L (L Ω) = L Ω := DFunLike.congr_fun il Ω
    have hh := ContinuousLinearMap.adjoint_inner_left L (L Ω) Ω
    rw [hl,ht] at hh
    exact hh.symm
  rw [mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,iq] at h
  have hΩ₀ : ‖⟪Ω,L Ω⟫_ℂ • Q‖ ≤ ‖L Ω‖^2 := by
    rw [show ‖⟪Ω,L Ω⟫_ℂ • Q‖ = ‖⟪Ω,L Ω⟫_ℂ‖ * ‖Q‖ from norm_smul _ Q,hw]
    exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans
      ((norm_inner_le_norm _ _).trans_eq (sq _).symm)
  rw [← hn']
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans h)).trans
    (add_le_add_left hΩ₀ _)

omit [CompleteSpace H] in
private theorem apply_contraction {Q : Op H} (h : ‖Q‖ ≤ 1) (x : H) :
    ‖Q x‖ ≤ ‖x‖ := by simpa only [one_mul] using Q.le_of_opNorm_le h x

omit [CompleteSpace H] in
private theorem move_error {Q : Op H} (h : ‖Q‖ ≤ 1) (x y : H) :
    ‖Q x‖ ≤ ‖x-y‖ + ‖Q y‖ := by
  have t := norm_sub_norm_le (Q x) (Q y)
  rw [← map_sub] at t
  exact sub_le_iff_le_add.mp (t.trans (apply_contraction h _))

omit [CompleteSpace H] in
private theorem split_output {Q L A : Op H} {t d : ℝ}
    (hn : ‖Q‖ ≤ 1) (high : ‖Q*L‖ ≤ d) (rest : ‖(1-L)*A‖ ≤ t) (x : H) :
    ‖Q (A x)‖ ≤ d * ‖A x‖ + t * ‖x‖ := by
  have e : Q (A x) = (Q*L) (A x) + Q (((1-L)*A) x) := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,map_sub,add_sub_cancel]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((Q*L).le_of_opNorm_le high _)
    ((apply_contraction hn _).trans (((1-L)*A).le_of_opNorm_le rest _)))

/-- At fixed threshold t² and fixed radius, no bound on the norm of A
enters. All estimates concern the chosen input and the adjoint vacuum. -/
theorem D6.local_bound {Q A : Op H} {r t d u : ℝ}
    (cut : Cutoff Ω Loc) (hr : 0 < r) (ha : Loc r (A * adj A))
    (hn : ‖Q‖ ≤ 1) (hq : adj Q = Q) (iq : Q * Q = Q)
    (measure : ∀ L, Loc r L → adj L = L → L * L = L → ‖L‖ ≤ 1 → ‖Q * (L - ⟪Ω,L Ω⟫_ℂ • (1 : Op H)) * Q‖ ≤ u)
    (ht : 0 < t) (hd : 0 < d) (hu : u ≤ d^2/2) (hv : ‖adj A Ω‖ ≤ t*d/2) (x : H) :
    ‖Q (A x)‖ ≤ d * ‖A x‖ + t * ‖x‖ := by
  obtain ⟨L,hl,sl,il,nl,large,small⟩ := cut r hr A ha (t^2) (by positivity)
  have hlv : ‖L Ω‖^2 ≤ d^2/4 := by
    refine large.trans ((div_le_iff₀ (by positivity : 0 < t^2)).mpr ?_)
    exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (by ring)
  have hlb := projection_bound hn hq iq sl il (measure L hl sl il nl)
  have high : ‖Q * L‖ ≤ d := le_of_sq_le_sq (hlb.trans (by nlinarith)) hd.le
  rw [Real.sqrt_sq ht.le] at small
  exact split_output hn high small x

/-- Fix a radius in scaled units. The physical radius may diverge. -/
theorem D6.choose_radius {b C d : ℝ} (hb : 0 < b) (hc : 0 ≤ C) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ E : ℝ, 0 < E →
      0 < b*η/E ∧ E*(b*η/E) ≤ 1 ∧ C * (E*(b*η/E)) ≤ d^2/2 := by
  let ρ := min 1 (d^2 / 2 / (C+1))
  have hp : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hu : (C+1) * ρ ≤ d^2/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C+1)).mp (min_le_right _ _)
  refine ⟨ρ/b,div_pos hp hb,?_⟩
  intro E hE
  rw [mul_div_cancel₀ _ hb.ne',mul_div_cancel₀ _ hE.ne']
  exact ⟨div_pos hp hE,min_le_left _ _,by linarith⟩

/-- Lift a fixed short smear. The accuracy a can be small compared to
the spectral threshold t². All choices precede that of the band vector. -/
theorem D6.lift_test {b c t d B η a : ℝ} (r : EnergyCut G P)
    (meas : Measurement P Ω Loc c) (cut : Cutoff Ω Loc)
    (approx : Approximation P Ω Loc S V b)
    (ht : 0 < t) (hd : 0 < d) (ha : 0 < a) (hat : a ≤ t) (had : a ≤ t*d/4)
    (budget : d*B ≤ t) (hη : 0 < η)
    (rad : ∀ E : ℝ, 0 < E →
      0 < b*η/E ∧ E*(b*η/E) ≤ 1 ∧ c * (E*(b*η/E)) ≤ d^2/2)
    (D : ℝ → Op H) (f : Test) (hf : tsupport (⇑f) ⊆ Metric.ball 0 η)
    (short : ∀ᶠ E in low, ‖scaled D E 1 - P E * S E f‖ ≤ t ∧ ‖S E f‖ ≤ B - t)
    (vac : Tendsto (fun E => V E (reflected f hf) Ω) low (𝓝 0)) :
    ∀ᶠ E in low, ‖scaled D E 1‖ ≤ 4*t := by
  filter_upwards [self_mem_nhdsWithin,meas,approx η hη f hf,short,
    Metric.tendsto_nhds.mp vac a ha] with E hE hm happ hs hv
  change 0 < E at hE
  rw [dist_zero_right] at hv
  obtain ⟨hr,hr1,hu⟩ := rad E hE
  have hn := r.contract E hE.le
  have hq : adj (P E) = P E := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right,r.hermitian E hE.le]
  have iq : P E * P E = P E := ContinuousLinearMap.ext (r.idem E hE.le)
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro x hx
  change ‖scaled D E 1 x‖ ≤ _
  obtain ⟨A,hA,hxA,hAΩ⟩ := happ x a ha
  have hvA : ‖adj A Ω‖ ≤ t*d/2 := by
    have h := (norm_sub_norm_le _ _).trans hAΩ
    linarith
  have hnorm : ‖A (P E x)‖ ≤ B := by
    have h := norm_sub_norm_le (A (P E x)) (S E f x)
    rw [norm_sub_rev] at h
    have h' := (S E f).le_of_opNorm_le hs.2 x
    rw [hx,mul_one] at h'
    linarith
  have hy := local_bound cut hr hA hn hq iq (hm _ hr hr1) ht hd hu hvA (P E x)
  have hinput := apply_contraction hn x
  have hg : ‖scaled D E 1 x - P E (S E f x)‖ ≤ t := by
    simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,hx,mul_one] using
      (scaled D E 1 - P E * S E f).le_of_opNorm_le hs.1 x
  have h1 := norm_sub_norm_le (scaled D E 1 x) (P E (S E f x))
  have h2 := move_error hn (S E f x) (A (P E x))
  linarith only [h1,h2,hg,hxA,hat,hy,mul_le_mul_of_nonneg_left hnorm hd.le,budget,
    mul_le_mul_of_nonneg_left (hinput.trans_eq hx) ht.le]

/-- The D4 compressed-smear output suffices. Only the error after
left compression must be small. The uniform bound is on the full
column, and the vacuum limit uses its own adjoint test. -/
theorem D6.of_short_smears {b c : ℝ} (r : EnergyCut G P) (hb : 0 < b) (hc : 0 ≤ c)
    (meas : Measurement P Ω Loc c) (cut : Cutoff Ω Loc)
    (approx : Approximation P Ω Loc S V b)
    (smear : ∃ M : ℝ, 0 ≤ M ∧ ∀ η > 0, ∀ t > 0, ∃ f h : Test,
      tsupport (⇑f) ⊆ Metric.ball 0 η ∧ (∀ z, h z = Complex.conjCLE (f z)) ∧
      Tendsto (fun E => V E h Ω) low (𝓝 0) ∧
      ∀ᶠ E in low, ‖scaled D E 1 - P E * S E f‖ ≤ t ∧ ‖S E f‖ ≤ M + t) :
    D =o[low] (fun x => x^5) := by
  obtain ⟨M,hM,sm⟩ := smear
  refine isLittleO_iff.mpr fun ε hε => ?_
  let t := ε / 4
  let B := M + 2*t + 1
  let d := t / B
  let a := min t (t*d/4)
  have ht : 0 < t := by unfold t; positivity
  have hB : 0 < B := by unfold B; positivity
  have hd : 0 < d := div_pos ht hB
  have ha : 0 < a := lt_min ht (by positivity)
  obtain ⟨η,hη,rad⟩ := choose_radius hb hc hd
  obtain ⟨f,h,hf,hh,vac,short⟩ := sm η hη t ht
  have eq : h = reflected f hf := by
    ext z
    exact hh z
  rw [eq] at vac
  have h := lift_test r meas cut approx ht hd ha (min_le_left _ _) (min_le_right _ _)
    (div_mul_cancel₀ t hB.ne').le hη rad D f hf
    (short.mono fun E h => ⟨h.1,h.2.trans (by unfold B; linarith)⟩) vac
  filter_upwards [self_mem_nhdsWithin,h] with E he hs
  change 0 < E at he
  rw [scaled,one_mul,show ‖(↑((E^5)⁻¹) : ℂ) • D E‖ =
    ‖(↑((E^5)⁻¹) : ℂ)‖ * ‖D E‖ from norm_smul _ (D E),Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (E^5)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < E^5)] at hs
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ E^5)]
  exact hs.trans_eq (by unfold t; ring)

/-- Xu D.3 for one real component. No support size, spectral threshold,
or short test depends on E. The energy threshold may depend on all three. -/
theorem D6.component {b c : ℝ} (r : EnergyCut G P) (hb : 0 < b) (hc : 0 ≤ c)
    (w : FieldGrowth D 5 C m)
    (real : ∀ᶠ x in low, adj (D x) = D x)
    (small : (fun x => D x Ω) =o[low] (fun x => x^5))
    (col : Column D Ω S) (dual : Column (fun x => adj (D x)) Ω V)
    (window : Window P D S) (dense : Density S)
    (meas : Measurement P Ω Loc c) (cut : Cutoff Ω Loc)
    (approx : Approximation P Ω Loc S V b) :
    D =o[low] (fun x => x^5) := by
  obtain ⟨g,hg⟩ := plateau window
  obtain ⟨q,cq,z,bound⟩ := uniform_column w col
  refine of_short_smears r hb hc meas cut approx ⟨|q g|,abs_nonneg _,?_⟩
  intro η hη t ht
  obtain ⟨f,hf,short⟩ := short_test dense cq z bound g hη ht
  refine ⟨f,reflected f hf,hf,fun _ => rfl,adjoint_vacuum w dual real small _,?_⟩
  filter_upwards [short,hg,self_mem_nhdsWithin] with E h hE he
  change 0 < E at he
  refine ⟨?_,h.2.trans (add_le_add (le_abs_self (q g)) le_rfl)⟩
  rw [← hE,← mul_sub]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (r.contract E he.le)).trans h.1)

/-! ## The finite tensor and the interface with Appendix E.2 -/

/-- The same D, P, vacuum, column and local algebra occur throughout.
Enlargements, test constants and thresholds may depend on the component. -/
theorem D6.strict {D : ι → ℝ → Op H} {M c : ℝ} (r : EnergyCut G P)
    (poly : ∀ i x, 0 < x → ‖D i x‖ ≤ M * (1+x)^m)
    (real : ∀ i, ∀ᶠ x in low, adj (D i x) = D i x)
    (vac : ∀ i, (fun x => D i x Ω) =o[low] (fun x => x^5))
    (big : magnitude D =O[low] (fun E => E^5))
    (hc : 0 ≤ c) (meas : Measurement P Ω Loc c) (cut : Cutoff Ω Loc)
    (smears : ∀ i, ∃ (S V : ℝ → Test →ₗ[ℂ] Op H) (b : ℝ), 0 < b ∧
      Column (D i) Ω S ∧ Column (fun x => adj (D i x)) Ω V ∧ Window P (D i) S ∧
      Density S ∧ Approximation P Ω Loc S V b) :
    magnitude D =o[low] (fun E => E^5) := by
  obtain ⟨C,hC⟩ := growth poly big
  have hs (i : ι) : D i =o[low] (fun E => E^5) := by
    obtain ⟨S,V,b,hb,col,dual,window,dense,approx⟩ := smears i
    exact component r hb hc (hC i) (real i) (vac i) col dual window dense meas cut approx
  refine isLittleO_iff.mpr fun ε hε => ?_
  have h : ∀ᶠ E in low, ∀ i, ‖D i E‖ ≤ ε * ‖E^5‖ :=
    eventually_all.mpr fun i => isLittleO_iff.mp (hs i) hε
  filter_upwards [h] with E he
  rw [Real.norm_of_nonneg (magnitude_nonneg D E)]
  exact (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ => he i

variable {A : ι → ℝ → Op H} {e₀ : ℝ}

omit [CompleteSpace H] in
/-- Exactly the smallness argument of XuGap.estimates_of_smeared and
XuGap.gap_of_tensor_shells. Both the cap and the tolerance are arbitrary. -/
theorem D6.start (h : magnitude A =o[low] (fun E => E^5)) (h₀ : 0 < e₀) :
    ∀ δ : ℝ, 0 < δ → ∃ e, 0 < e ∧ e ≤ e₀ ∧ magnitude A e ≤ δ * e^5 := by
  intro δ hδ
  obtain ⟨e,he,h⟩ := ((show ∀ᶠ e in low, e ∈ Ioc 0 e₀ from Ioc_mem_nhdsGT h₀).and
    (isLittleO_iff.mp h hδ)).exists
  rw [Real.norm_of_nonneg (magnitude_nonneg A e),Real.norm_of_nonneg (pow_nonneg he.1.le 5)] at h
  exact ⟨e,he.1,he.2,h⟩

variable {κ : Type*} [Fintype κ] [Nonempty κ] {grad : κ → ℝ → Op H}

/-- Downstream type check on the original projections and operators.
The shell interpolation and the E.2 family remain independent inputs. -/
theorem D6.estimates (r : EnergyCut G P) (h₀ : 0 < e₀)
    (restrict : ∀ i x y, 0 < x → x ≤ y → A i x = (P x).comp ((A i y).comp (P x)))
    (h : magnitude A =o[low] (fun E => E^5))
    (shell : ShellFamily A grad e₀) (ward : SmearedFamily A grad e₀) :
    BandEstimates P A grad e₀ :=
  estimates_of_smeared (fun x hx => r.contract x hx.le) restrict (start h h₀)
    (split_of_shell shell) ward

/-- Feed D6 directly into the shrinking-band argument, with the raw
output of D1 at the same energies. This corollary adds the stated
E.2 and nesting hypotheses to strict smallness. -/
theorem D6.application {D : ι → ℝ → Op H} {M c : ℝ} (r : EnergyCut G P)
    (poly : ∀ i x, 0 < x → ‖D i x‖ ≤ M * (1+x)^m)
    (real : ∀ i, ∀ᶠ x in low, adj (D i x) = D i x)
    (vac : ∀ i, (fun x => D i x Ω) =o[low] (fun x => x^5))
    (big : magnitude D =O[low] (fun E => E^5))
    (hc : 0 ≤ c) (meas : Measurement P Ω Loc c) (cut : Cutoff Ω Loc)
    (smears : ∀ i, ∃ (S V : ℝ → Test →ₗ[ℂ] Op H) (b : ℝ), 0 < b ∧
      Column (D i) Ω S ∧ Column (fun x => adj (D i x)) Ω V ∧ Window P (D i) S ∧
      Density S ∧ Approximation P Ω Loc S V b)
    (h₀ : 0 < e₀)
    (restrict : ∀ i x y, 0 < x → x ≤ y → D i x = (P x).comp ((D i y).comp (P x)))
    (shells : ∃ K : ℝ, 0 ≤ K ∧ ∀ E, 0 < E → E ≤ e₀ → ∃ T : Translations H,
      ∀ i, Nonempty (TensorBand T (D i E) (fun j => grad j E) E K))
    (ward : SmearedFamily D grad e₀) :
    BandEstimates P D grad e₀ ∧ ∃ e, 0 < e ∧ e ≤ e₀ ∧ ∀ i, D i (e/2) = 0 := by
  have hs := strict r poly real vac big hc meas cut smears
  have sf : ShellFamily D grad e₀ := by
    obtain ⟨K,hk,hshell⟩ := shells
    refine ⟨unitCut,K,hk,?_⟩
    intro E he he₀ i
    obtain ⟨T,hT⟩ := hshell E he he₀
    obtain ⟨w⟩ := hT i
    exact ⟨TensorBand.control (grad := grad) w⟩
  have bands := estimates r h₀ restrict hs sf ward
  exact ⟨bands,bands.zero_compression⟩

#print axioms XuGap.D6.growth
#print axioms XuGap.D6.scaled_bound
#print axioms XuGap.D6.scaled_vacuum
#print axioms XuGap.D6.column_data
#print axioms XuGap.D6.column_bounds
#print axioms XuGap.D6.uniform_column
#print axioms XuGap.D6.column_vacuum
#print axioms XuGap.D6.physical_window
#print axioms XuGap.D6.plateau
#print axioms XuGap.D6.density_of_cone
#print axioms XuGap.D6.short_test
#print axioms XuGap.D6.reflected_apply
#print axioms XuGap.D6.adjoint_vacuum
#print axioms XuGap.D6.approximation_of_dual
#print axioms XuGap.D6.test_scale
#print axioms XuGap.D6.physical_approximation
#print axioms XuGap.D6.projection_bound
#print axioms XuGap.D6.local_bound
#print axioms XuGap.D6.choose_radius
#print axioms XuGap.D6.lift_test
#print axioms XuGap.D6.of_short_smears
#print axioms XuGap.D6.component
#print axioms XuGap.D6.strict
#print axioms XuGap.D6.start
#print axioms XuGap.D6.estimates
#print axioms XuGap.D6.application

end XuGap
