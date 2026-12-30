import LatticeWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Quantitative Fourier coefficient estimates for the fixed-list local
Fourier lift. We derive integration by parts from the existing fundamental
theorem of calculus, with actual complex exponential phase and explicit
endpoint jet condition. -/
open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Step16Joint

def lambda (ω : ℝ) : ℂ := (ω : ℂ) * Complex.I

def phase (ω t : ℝ) : ℂ := Complex.exp (lambda ω * (t : ℂ))

theorem phase_norm (ω t : ℝ) : ‖phase ω t‖ = 1 := by
  unfold phase lambda
  rw [show (ω : ℂ) * Complex.I * (t : ℂ) = ((ω*t : ℝ) : ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem lambda_norm (ω : ℝ) : ‖lambda ω‖ = |ω| := by
  simp [lambda, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]

theorem lambda_ne_zero {ω : ℝ} (hω : ω ≠ 0) : lambda ω ≠ 0 := by
  unfold lambda
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero

theorem phase_hasDerivAt (ω t : ℝ) :
    HasDerivAt (phase ω) (lambda ω * phase ω t) t := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    change HasDerivAt (⇑Complex.ofRealCLM) 1 t
    simpa using Complex.ofRealCLM.hasDerivAt (x := t)
  have he := (hc.const_mul (lambda ω)).cexp
  change HasDerivAt (fun x : ℝ => Complex.exp (lambda ω * (x:ℂ)))
    (lambda ω * Complex.exp (lambda ω * (t:ℂ))) t
  simpa only [mul_one, mul_comm (Complex.exp (lambda ω * (t:ℂ))) (lambda ω)] using he

theorem phase_continuous (ω : ℝ) : Continuous (phase ω) :=
  continuous_iff_continuousAt.mpr fun x => (phase_hasDerivAt ω x).continuousAt

def oscIntegral (a b ω : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ t in a..b, phase ω t * f t

/-- Finite-interval oscillatory coefficient derivative identity. The
endpoint product condition makes the boundary term zero. All integrands
are continuous, so both terms are integrable on the actual interval. -/
theorem oscIntegral_ibp (a b ω : ℝ) (f g : ℝ → ℂ)
    (hω : ω ≠ 0) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (g x) x)
    (hbd : phase ω b * f b = phase ω a * f a) :
    oscIntegral a b ω f = (-lambda ω)⁻¹ * oscIntegral a b ω g := by
  have hp := phase_continuous ω
  have hFTC : ∫ t in a..b,
      phase ω t * g t + lambda ω * (phase ω t * f t) = 0 := by
    have H (x) (hx : x ∈ uIcc a b) : HasDerivAt
        (fun t => phase ω t * f t)
        (phase ω x * g x + lambda ω * (phase ω x * f x)) x := by
      have he := (phase_hasDerivAt ω x).mul (hd x hx)
      convert he using 1 <;> first | rfl | ring
    have hint : IntervalIntegrable (fun t => phase ω t * g t +
      lambda ω * (phase ω t * f t)) volume a b :=
      ((hp.mul hg).add (continuous_const.mul (hp.mul hf))).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H hint, hbd, sub_self]
  rw [intervalIntegral.integral_add (f := fun t => phase ω t * g t)
    (g := fun t => lambda ω * (phase ω t * f t))
    ((hp.mul hg).intervalIntegrable a b)
    ((continuous_const.mul (hp.mul hf)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul] at hFTC
  change oscIntegral a b ω g + lambda ω * oscIntegral a b ω f = 0 at hFTC
  have hn : -lambda ω ≠ 0 := neg_ne_zero.mpr (lambda_ne_zero hω)
  rw [inv_mul_eq_div, eq_div_iff hn]
  linear_combination -hFTC

/-- Repeated integration by parts on an actual derivative tower. -/
theorem oscIntegral_iteratedDeriv (a b ω : ℝ) (r : ℕ) (f : ℝ → ℂ)
    (hω : ω ≠ 0) (hsm : ContDiff ℝ r f)
    (hend : ∀ j < r,
      phase ω b * iteratedDeriv j f b = phase ω a * iteratedDeriv j f a) :
    oscIntegral a b ω f = ((-lambda ω)⁻¹)^r *
      oscIntegral a b ω (iteratedDeriv r f) := by
  have H : ∀ j ≤ r, oscIntegral a b ω f = ((-lambda ω)⁻¹)^j *
      oscIntegral a b ω (iteratedDeriv j f) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro h
      have hj : j < r := lt_of_lt_of_le (Nat.lt_succ_self j) h
      have hf := hsm.continuous_iteratedDeriv j (by exact_mod_cast hj.le)
      have hg := hsm.continuous_iteratedDeriv (j+1) (by exact_mod_cast h)
      have hd (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
        rw [iteratedDeriv_succ]
        exact (hsm.differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt
      have hb := oscIntegral_ibp a b ω (iteratedDeriv j f) (iteratedDeriv (j+1) f)
        hω hf hg (fun x _ => hd x) (hend j hj)
      rw [ih hj.le, hb, pow_succ, mul_assoc]
  exact H r le_rfl

/-- If a smooth compact bump is zero on neighborhoods of both endpoints
then every boundary jet vanishes, hence the endpoint condition for all
orders holds. -/
theorem endpoint_derivative_zero (f : ℝ → ℂ) (a : ℝ)
    (h : f =ᶠ[𝓝 a] 0) (j : ℕ) : iteratedDeriv j f a = 0 := by
  rw [h.iteratedDeriv_eq j]
  simp [Pi.zero_def]

theorem oscIntegral_iteratedDeriv_compact (a b ω : ℝ) (r : ℕ) (f : ℝ → ℂ)
    (hω : ω ≠ 0) (hsm : ContDiff ℝ r f)
    (ha : f =ᶠ[𝓝 a] 0) (hb : f =ᶠ[𝓝 b] 0) :
    oscIntegral a b ω f = ((-lambda ω)⁻¹)^r *
      oscIntegral a b ω (iteratedDeriv r f) := by
  apply oscIntegral_iteratedDeriv a b ω r f hω hsm
  intro j _
  simp [endpoint_derivative_zero f a ha j, endpoint_derivative_zero f b hb j]

#print axioms phase_norm
#print axioms lambda_norm
#print axioms phase_hasDerivAt
#print axioms oscIntegral_ibp
#print axioms oscIntegral_iteratedDeriv
#print axioms endpoint_derivative_zero
#print axioms oscIntegral_iteratedDeriv_compact


theorem oscIntegral_norm_bound (a b ω : ℝ) (f : ℝ → ℂ) (M : ℝ)
    (hb : ∀ t ∈ uIoc a b, ‖f t‖ ≤ M) :
    ‖oscIntegral a b ω f‖ ≤ M * |b-a| := by
  unfold oscIntegral
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [norm_mul, phase_norm, one_mul]
  exact hb t ht

/-- Coefficient on the unit-period rescaled compact box. Other positive
periods are obtained by the chosen affine coordinate rescaling. -/
def unitCoeff (a : ℝ) (n : ℤ) (f : ℝ → ℂ) : ℂ :=
  oscIntegral a (a+1) (-2 * Real.pi * (n : ℝ)) f

theorem unitFreq_abs (n : ℤ) :
    |-2 * Real.pi * (n : ℝ)| = 2 * Real.pi * (n.natAbs : ℝ) := by
  have hcast : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hcast, abs_mul, show |-2 * Real.pi| = 2 * Real.pi by
    rw [abs_of_nonpos (by linarith [Real.pi_pos] : -2 * Real.pi ≤ 0)]
    ring]

theorem unitFreq_ne_zero {n : ℤ} (hn : n ≠ 0) :
    -2 * Real.pi * (n : ℝ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') (by exact_mod_cast hn)

/-- Actual one-dimensional repeated-IBP coefficient estimate with the
written power (1+|n|)^(-r), including an explicit pi factor. -/
theorem unitCoeff_nonzero_bound (a : ℝ) (n : ℤ) (r : ℕ) (f : ℝ → ℂ)
    (hn : n ≠ 0) (hsm : ContDiff ℝ r f)
    (ha : f =ᶠ[𝓝 a] 0) (hb : f =ᶠ[𝓝 (a+1)] 0)
    (Mr : ℝ) (hM : 0 ≤ Mr)
    (hderiv : ∀ t ∈ uIoc a (a+1), ‖iteratedDeriv r f t‖ ≤ Mr) :
    ‖unitCoeff a n f‖ ≤ (Mr / Real.pi^r) / ((n.natAbs:ℝ)+1)^r := by
  unfold unitCoeff
  rw [oscIntegral_iteratedDeriv_compact a (a+1) _ r f (unitFreq_ne_zero hn) hsm ha hb,
    norm_mul, norm_pow, norm_inv, norm_neg, lambda_norm, unitFreq_abs, inv_pow]
  have hnorm := oscIntegral_norm_bound a (a+1) (-2 * Real.pi * (n : ℝ))
    (iteratedDeriv r f) Mr hderiv
  rw [show a+1-a = 1 by ring, abs_one, mul_one] at hnorm
  have hnat : (1:ℝ) ≤ (n.natAbs:ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by
      intro hz; exact hn (Int.natAbs_eq_zero.mp hz)))
  have hp : 0 < (Real.pi*((n.natAbs:ℝ)+1))^r := by positivity
  have hle : Real.pi*((n.natAbs:ℝ)+1) ≤ 2*Real.pi*(n.natAbs:ℝ) := by
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ (n.natAbs:ℝ)-1 by linarith)]
  calc
    _ ≤ ((2 * Real.pi * (n.natAbs : ℝ)) ^ r)⁻¹ * Mr :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = Mr / (2 * Real.pi * (n.natAbs:ℝ))^r := by ring
    _ ≤ Mr / (Real.pi*((n.natAbs:ℝ)+1))^r :=
      div_le_div_of_nonneg_left hM hp (pow_le_pow_left₀ (by positivity) hle _)
    _ = _ := by rw [mul_pow]; ring

/-- Zero frequency is treated directly, without an artificial inverse. -/
theorem unitCoeff_bound_all (a : ℝ) (n : ℤ) (r : ℕ) (f : ℝ → ℂ)
    (hsm : ContDiff ℝ r f)
    (ha : f =ᶠ[𝓝 a] 0) (hb : f =ᶠ[𝓝 (a+1)] 0)
    (M0 Mr : ℝ) (hMr : 0 ≤ Mr)
    (hzero : ∀ t ∈ uIoc a (a+1), ‖f t‖ ≤ M0)
    (hderiv : ∀ t ∈ uIoc a (a+1), ‖iteratedDeriv r f t‖ ≤ Mr) :
    ‖unitCoeff a n f‖ ≤ max M0 (Mr / Real.pi^r) / ((n.natAbs:ℝ)+1)^r := by
  by_cases hn : n = 0
  · subst n
    have h := oscIntegral_norm_bound a (a+1) (-2 * Real.pi * ((0:ℤ):ℝ)) f M0 hzero
    rw [show a+1-a = 1 by ring, abs_one, mul_one] at h
    simpa [unitCoeff] using h.trans (le_max_left M0 (Mr / Real.pi^r))
  · exact (unitCoeff_nonzero_bound a n r f hn hsm ha hb Mr hMr hderiv).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms oscIntegral_norm_bound
#print axioms unitFreq_abs
#print axioms unitCoeff_nonzero_bound
#print axioms unitCoeff_bound_all

/-- The restricted unit coordinate Haar lift on a concrete interval. -/
def unitIntervalMeasure (a : ℝ) : Measure ℝ :=
  volume.restrict (Ioc a (a+1))

instance (a : ℝ) : IsProbabilityMeasure (unitIntervalMeasure a) := by
  constructor
  simp [unitIntervalMeasure, Real.volume_Ioc]

def cubeMeasure (d : ℕ) (a : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun i => unitIntervalMeasure (a i))

instance (d : ℕ) (a : Fin d → ℝ) : IsProbabilityMeasure (cubeMeasure d a) := by
  unfold cubeMeasure
  infer_instance

def cubePhase (d : ℕ) (n : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  ∏ i, phase (-2 * Real.pi * (n i : ℝ)) (x i)

theorem cubePhase_norm (d : ℕ) (n : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖cubePhase d n x‖ = 1 := by
  simp [cubePhase, norm_prod, phase_norm]

def cubeCoeff (d : ℕ) (a : Fin d → ℝ) (n : Fin d → ℤ)
    (f : (Fin d → ℝ) → ℂ) : ℂ :=
  ∫ x, cubePhase d n x * f x ∂cubeMeasure d a

theorem cubePhase_insertNth {d : ℕ} (n : Fin (d+1) → ℤ) (i : Fin (d+1))
    (t : ℝ) (y : Fin d → ℝ) :
    cubePhase (d+1) n (Fin.insertNth i t y) =
      phase (-2 * Real.pi * (n i : ℝ)) t *
      cubePhase d (fun j => n (i.succAbove j)) y := by
  unfold cubePhase
  rw [Fin.prod_univ_succAbove _ i]
  simp

/-- Actual coordinate Fubini splitting of the multidimensional coefficient;
no Fourier/IBP conclusion is assumed as a premise. -/
theorem cubeCoeff_split {d : ℕ} (a : Fin (d+1) → ℝ) (n : Fin (d+1) → ℤ)
    (i : Fin (d+1)) (f : (Fin (d+1) → ℝ) → ℂ)
    (hint : Integrable (fun x => cubePhase (d+1) n x * f x) (cubeMeasure (d+1) a)) :
    cubeCoeff (d+1) a n f =
      ∫ y, cubePhase d (fun j => n (i.succAbove j)) y *
        unitCoeff (a i) (n i) (fun t => f (Fin.insertNth i t y))
        ∂cubeMeasure d (fun j => a (i.succAbove j)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i
  have he : MeasurePreserving e (cubeMeasure (d+1) a)
      ((unitIntervalMeasure (a i)).prod (cubeMeasure d (fun j => a (i.succAbove j)))) :=
    measurePreserving_piFinSuccAbove (fun j => unitIntervalMeasure (a j)) i
  have hs := he.symm
  let g := fun z : ℝ × (Fin d → ℝ) => cubePhase (d+1) n (e.symm z) * f (e.symm z)
  have hg : Integrable g ((unitIntervalMeasure (a i)).prod
      (cubeMeasure d (fun j => a (i.succAbove j)))) :=
    (hs.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  unfold cubeCoeff
  rw [← hs.integral_comp' (fun x => cubePhase (d+1) n x * f x)]
  change (∫ z, g z ∂_) = _
  rw [integral_prod_symm g hg]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [g, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  simp only [Equiv.coe_fn_mk, cubePhase_insertNth]
  simp only [unitCoeff, oscIntegral, intervalIntegral.integral_of_le (by linarith : a i ≤ a i+1), unitIntervalMeasure]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  ring

#print axioms cubePhase_norm
#print axioms cubePhase_insertNth
#print axioms cubeCoeff_split

/-- Choosing a coordinate and applying repeated IBP to each fiber yields
the complete coefficient estimate on the rescaled larger compact box. -/
theorem cubeCoeff_coord_bound {d r : ℕ} (a : Fin (d+1) → ℝ) (n : Fin (d+1) → ℤ)
    (i : Fin (d+1)) (f : (Fin (d+1) → ℝ) → ℂ)
    (hint : Integrable (fun x => cubePhase (d+1) n x * f x) (cubeMeasure (d+1) a))
    (M0 Mr : ℝ) (hMr : 0 ≤ Mr)
    (hsm : ∀ y : Fin d → ℝ, ContDiff ℝ r (fun t => f (Fin.insertNth i t y)))
    (ha : ∀ y : Fin d → ℝ, (fun t => f (Fin.insertNth i t y)) =ᶠ[𝓝 (a i)] 0)
    (hb : ∀ y : Fin d → ℝ, (fun t => f (Fin.insertNth i t y)) =ᶠ[𝓝 (a i+1)] 0)
    (hzero : ∀ (y : Fin d → ℝ) t, t ∈ uIoc (a i) (a i+1) → ‖f (Fin.insertNth i t y)‖ ≤ M0)
    (hderiv : ∀ (y : Fin d → ℝ) t, t ∈ uIoc (a i) (a i+1) →
      ‖iteratedDeriv r (fun s => f (Fin.insertNth i s y)) t‖ ≤ Mr) :
    ‖cubeCoeff (d+1) a n f‖ ≤ max M0 (Mr / Real.pi^r) / ((n i).natAbs+1 : ℝ)^r := by
  rw [cubeCoeff_split a n i f hint]
  have h := norm_integral_le_of_norm_le_const (μ := cubeMeasure d (fun j => a (i.succAbove j)))
    (f := fun y => cubePhase d (fun j => n (i.succAbove j)) y *
        unitCoeff (a i) (n i) (fun t => f (Fin.insertNth i t y)))
    (C := max M0 (Mr / Real.pi^r) / ((n i).natAbs+1 : ℝ)^r) (by
      filter_upwards [] with y
      rw [norm_mul, cubePhase_norm, one_mul]
      exact unitCoeff_bound_all (a i) (n i) r _ (hsm y) (ha y) (hb y)
        M0 Mr hMr (hzero y) (hderiv y))
  simpa using h

/-- All coordinate derivative bounds imply decay in the actual sup frequency
radius; the dimension here is positive (the empty product is a scalar). -/
theorem cubeCoeff_radius_bound {d r : ℕ} (a : Fin (d+1) → ℝ) (n : Fin (d+1) → ℤ)
    (f : (Fin (d+1) → ℝ) → ℂ)
    (hint : Integrable (fun x => cubePhase (d+1) n x * f x) (cubeMeasure (d+1) a))
    (M0 Mr : ℝ) (hMr : 0 ≤ Mr)
    (hsm : ∀ (i : Fin (d+1)) (y : Fin d → ℝ), ContDiff ℝ r (fun t => f (Fin.insertNth i t y)))
    (ha : ∀ (i : Fin (d+1)) (y : Fin d → ℝ), (fun t => f (Fin.insertNth i t y)) =ᶠ[𝓝 (a i)] 0)
    (hb : ∀ (i : Fin (d+1)) (y : Fin d → ℝ), (fun t => f (Fin.insertNth i t y)) =ᶠ[𝓝 (a i+1)] 0)
    (hzero : ∀ (i : Fin (d+1)) (y : Fin d → ℝ) t, t ∈ uIoc (a i) (a i+1) → ‖f (Fin.insertNth i t y)‖ ≤ M0)
    (hderiv : ∀ (i : Fin (d+1)) (y : Fin d → ℝ) t, t ∈ uIoc (a i) (a i+1) →
      ‖iteratedDeriv r (fun s => f (Fin.insertNth i s y)) t‖ ≤ Mr) :
    ‖cubeCoeff (d+1) a n f‖ ≤ max M0 (Mr / Real.pi^r) / ((radius n : ℝ)+1)^r := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (d+1))).Nonempty)
    (fun j => (n j).natAbs)
  change radius n = (n i).natAbs at hi
  rw [hi]
  exact cubeCoeff_coord_bound a n i f hint M0 Mr hMr (hsm i) (ha i) (hb i) (hzero i) (hderiv i)

/-- Exact exponent budget after inserting the polynomial growth weight
of the fixed-list product Fourier series. -/
theorem coeff_weighted_bound {d : ℕ} (n : Fin d → ℤ) (m : ℕ) (C : ℝ)
    (_hC : 0 ≤ C) (c : ℂ)
    (h : ‖c‖ ≤ C / ((radius n : ℝ)+1)^(m+d+2)) :
    ((radius n : ℝ)+1)^m * ‖c‖ ≤ C * weight d n := by
  have hp : 0 < ((radius n : ℝ)+1)^m := by positivity
  have hq : 0 < ((radius n : ℝ)+1)^(d+2) := by positivity
  calc
    _ ≤ ((radius n : ℝ)+1)^m * (C / ((radius n : ℝ)+1)^(m+d+2)) :=
      mul_le_mul_of_nonneg_left h hp.le
    _ = _ := by
      rw [show m+d+2 = m+(d+2) by omega, pow_add, weight]
      field_simp

/-- Absolute summability of the polynomially weighted true coefficient
family, now from local compact-slice IBP, not an assumed coefficient decay. -/
theorem summable_weighted_cubeCoeff {d : ℕ} (a : Fin (d+1) → ℝ)
    (f : (Fin (d+1) → ℝ) → ℂ) (m : ℕ)
    (hint : ∀ n : Fin (d+1) → ℤ, Integrable (fun x => cubePhase (d+1) n x * f x) (cubeMeasure (d+1) a))
    (M0 Mr : ℝ) (hMr : 0 ≤ Mr)
    (hsm : ∀ (i : Fin (d+1)) (y : Fin d → ℝ), ContDiff ℝ (m+(d+1)+2) (fun t => f (Fin.insertNth i t y)))
    (ha : ∀ (i : Fin (d+1)) (y : Fin d → ℝ), (fun t => f (Fin.insertNth i t y)) =ᶠ[𝓝 (a i)] 0)
    (hb : ∀ (i : Fin (d+1)) (y : Fin d → ℝ), (fun t => f (Fin.insertNth i t y)) =ᶠ[𝓝 (a i+1)] 0)
    (hzero : ∀ (i : Fin (d+1)) (y : Fin d → ℝ) t, t ∈ uIoc (a i) (a i+1) → ‖f (Fin.insertNth i t y)‖ ≤ M0)
    (hderiv : ∀ (i : Fin (d+1)) (y : Fin d → ℝ) t, t ∈ uIoc (a i) (a i+1) →
      ‖iteratedDeriv (m+(d+1)+2) (fun s => f (Fin.insertNth i s y)) t‖ ≤ Mr) :
    Summable (fun n : Fin (d+1) → ℤ => ((radius n : ℝ)+1)^m * ‖cubeCoeff (d+1) a n f‖) := by
  let C := max M0 (Mr / Real.pi^(m+(d+1)+2))
  have hC : 0 ≤ C := (div_nonneg hMr (by positivity)).trans (le_max_right _ _)
  apply ((summable_weight (d+1)).mul_left C).of_nonneg_of_le
  · intro n; positivity
  · intro n
    exact coeff_weighted_bound n m C hC _ (cubeCoeff_radius_bound a n f (hint n) M0 Mr hMr hsm ha hb hzero hderiv)

#print axioms cubeCoeff_coord_bound
#print axioms cubeCoeff_radius_bound
#print axioms coeff_weighted_bound
#print axioms summable_weighted_cubeCoeff

/-- Coordinate line as an actual affine map with unit direction vector. -/
def coordLine {d : ℕ} (i : Fin (d+1)) : ℝ →L[ℝ] (Fin (d+1) → ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i 1)

theorem insertNth_affine {d : ℕ} (i : Fin (d+1)) (y : Fin d → ℝ) (t : ℝ) :
    Fin.insertNth i t y = Fin.insertNth i 0 y + coordLine i t := by
  ext j
  by_cases h : j = i
  · subst j
    simp [coordLine, Pi.smul_apply]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp [coordLine, Pi.smul_apply]

theorem contDiff_slice {d r : ℕ} (i : Fin (d+1)) (y : Fin d → ℝ)
    (f : (Fin (d+1) → ℝ) → ℂ) (h : ContDiff ℝ r f) :
    ContDiff ℝ r (fun t => f (Fin.insertNth i t y)) := by
  rw [show (fun t : ℝ => f (Fin.insertNth (α := fun _ => ℝ) i t y)) = (fun t => f (Fin.insertNth i 0 y + coordLine i t)) from funext (fun t => congrArg f (insertNth_affine i y t))]
  exact h.comp (contDiff_const.add (coordLine i).contDiff)

theorem slice_deriv_bound {d r : ℕ} (i : Fin (d+1)) (y : Fin d → ℝ)
    (f : (Fin (d+1) → ℝ) → ℂ) (h : ContDiff ℝ r f) (t : ℝ) :
    ‖iteratedDeriv r (fun s => f (Fin.insertNth i s y)) t‖ ≤
      ‖iteratedFDeriv ℝ r f (Fin.insertNth i t y)‖ := by
  let b := Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) y
  let g := fun x : Fin (d+1) → ℝ => f (b + x)
  have hg : ContDiff ℝ r g := h.comp (contDiff_const.add contDiff_id)
  rw [show (fun s => f (Fin.insertNth i s y)) = g ∘ coordLine i by
    ext s; exact congrArg f (insertNth_affine i y s)]
  rw [iteratedDeriv_eq_iteratedFDeriv, (coordLine i).iteratedFDeriv_comp_right hg t le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change ‖iteratedFDeriv ℝ r (fun x => f (b+x)) (coordLine i t) (fun _ => coordLine i 1)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left, ← show Fin.insertNth i t y = b + coordLine i t from insertNth_affine i y t]
  simpa [coordLine, Pi.norm_single] using
    (iteratedFDeriv ℝ r f (Fin.insertNth i t y)).le_opNorm (fun _ => coordLine i 1)

theorem compact_support_global_bound {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] {f : X → E} (hf : Continuous f)
    (hs : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hs.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [Function.notMem_support.mp (fun h => hx (subset_tsupport f h)), norm_zero]
    exact le_max_right _ _

theorem cubePhase_continuous (d : ℕ) (n : Fin d → ℤ) :
    Continuous (cubePhase d n) := by
  unfold cubePhase phase
  apply continuous_finsetProd
  intro i _
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_apply i)))

theorem cubeCoeff_integrable (d : ℕ) (a : Fin d → ℝ) (n : Fin d → ℤ)
    (f : (Fin d → ℝ) → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => cubePhase d n x * f x) (cubeMeasure d a) := by
  apply Continuous.integrable_of_hasCompactSupport ((cubePhase_continuous d n).mul hf)
  exact hs.mul_left

theorem slice_endpoint_zero {d : ℕ} (a : Fin (d+1) → ℝ)
    (f : (Fin (d+1) → ℝ) → ℂ) (hs : tsupport f ⊆ (univ : Set (Fin (d+1))).pi (fun j => Ioo (a j) (a j+1)))
    (i : Fin (d+1)) (y : Fin d → ℝ) (t : ℝ)
    (ht : t ≤ a i ∨ a i+1 ≤ t) :
    (fun s => f (Fin.insertNth i s y)) =ᶠ[𝓝 t] 0 := by
  have hn : Fin.insertNth i t y ∉ tsupport f := by
    intro hx
    have h := hs hx
    have hi := h i (mem_univ i)
    have h1 := hi.1
    have h2 := hi.2
    simp only [Fin.insertNth_apply_same] at h1 h2
    rcases ht with ht | ht <;> linarith
  have he := notMem_tsupport_iff_eventuallyEq.mp hn
  have hc : Continuous (fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) i s y) := by
    rw [show (fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) i s y) = (fun s => Fin.insertNth i 0 y + coordLine i s) from funext (insertNth_affine i y)]
    exact continuous_const.add (coordLine i).continuous
  exact hc.continuousAt.eventually he

/-- For a globally C^r compactly supported test in the interior of the
unit box, all slice conditions and Fubini integrability follow automatically.
No hypothesized Fourier series or spectral estimate is used. -/
theorem summable_weighted_cubeCoeff_compact {d : ℕ} (a : Fin (d+1) → ℝ)
    (f : (Fin (d+1) → ℝ) → ℂ) (m : ℕ)
    (hsm : ContDiff ℝ (m+(d+1)+2) f)
    (hcs : HasCompactSupport f)
    (hs : tsupport f ⊆ (univ : Set (Fin (d+1))).pi (fun i => Ioo (a i) (a i+1))) :
    Summable (fun n : Fin (d+1) → ℤ => ((radius n : ℝ)+1)^m * ‖cubeCoeff (d+1) a n f‖) := by
  obtain ⟨M0, _, hM0⟩ := compact_support_global_bound hsm.continuous hcs
  obtain ⟨Mr, hMr0, hMr⟩ := compact_support_global_bound
    (hsm.continuous_iteratedFDeriv (m := m+(d+1)+2) le_rfl)
    (hcs.iteratedFDeriv (m+(d+1)+2) (𝕜 := ℝ))
  apply summable_weighted_cubeCoeff a f m
    (fun n => cubeCoeff_integrable _ a n f hsm.continuous hcs) M0 Mr hMr0
  · intro i y; exact contDiff_slice i y f hsm
  · intro i y; exact slice_endpoint_zero a f hs i y (a i) (Or.inl le_rfl)
  · intro i y; exact slice_endpoint_zero a f hs i y (a i+1) (Or.inr le_rfl)
  · intro i y t _; exact hM0 _
  · intro i y t _; exact (slice_deriv_bound i y f hsm t).trans (hMr _)

#print axioms insertNth_affine
#print axioms contDiff_slice
#print axioms slice_deriv_bound
#print axioms compact_support_global_bound
#print axioms cubePhase_continuous
#print axioms cubeCoeff_integrable
#print axioms slice_endpoint_zero
#print axioms summable_weighted_cubeCoeff_compact

/-- Quantitative compact-test version: constants are exactly the global
zeroth and order-r Fréchet derivative sup bounds, not newly chosen
test-dependent constants. -/
theorem cubeCoeff_bound_compact {d r : ℕ} (a : Fin (d+1) → ℝ)
    (n : Fin (d+1) → ℤ) (f : (Fin (d+1) → ℝ) → ℂ)
    (hsm : ContDiff ℝ r f) (hcs : HasCompactSupport f)
    (hs : tsupport f ⊆ (univ : Set (Fin (d+1))).pi (fun i => Ioo (a i) (a i+1)))
    (M0 Mr : ℝ) (hMr : 0 ≤ Mr)
    (hM0 : ∀ x, ‖f x‖ ≤ M0)
    (hM : ∀ x, ‖iteratedFDeriv ℝ r f x‖ ≤ Mr) :
    ‖cubeCoeff (d+1) a n f‖ ≤ max M0 (Mr / Real.pi^r) / ((radius n : ℝ)+1)^r := by
  apply cubeCoeff_radius_bound a n f (cubeCoeff_integrable _ a n f hsm.continuous hcs) M0 Mr hMr
  · intro i y; exact contDiff_slice i y f hsm
  · intro i y; exact slice_endpoint_zero a f hs i y (a i) (Or.inl le_rfl)
  · intro i y; exact slice_endpoint_zero a f hs i y (a i+1) (Or.inr le_rfl)
  · intro i y t _; exact hM0 _
  · intro i y t _; exact (slice_deriv_bound i y f hsm t).trans (hM _)

/-- Identification of the domain with the product cell used in
Mathlib's mFourierCoeff_eq_integral. -/
theorem cubeMeasure_eq_restrict (d : ℕ) (a : Fin d → ℝ) :
    cubeMeasure d a = volume.restrict {x | ∀ i, x i ∈ Ioc (a i) (a i+1)} := by
  unfold cubeMeasure unitIntervalMeasure
  rw [volume_pi, ← Measure.restrict_pi_pi]
  congr 1
  ext x
  simp

/-- In particular the actual complex coefficient family is summable,
which is precisely the convergence premise of the torus Fourier API
once the periodic quotient lift has been identified. -/
theorem summable_cubeCoeff_compact {d : ℕ} (a : Fin (d+1) → ℝ)
    (f : (Fin (d+1) → ℝ) → ℂ)
    (hsm : ContDiff ℝ ((d+1)+2 : ℕ) f)
    (hcs : HasCompactSupport f)
    (hs : tsupport f ⊆ (univ : Set (Fin (d+1))).pi (fun i => Ioo (a i) (a i+1))) :
    Summable (fun n : Fin (d+1) → ℤ => cubeCoeff (d+1) a n f) := by
  apply Summable.of_norm
  simpa using summable_weighted_cubeCoeff_compact a f 0 (by simpa using hsm) hcs hs

#print axioms cubeCoeff_bound_compact
#print axioms cubeMeasure_eq_restrict
#print axioms summable_cubeCoeff_compact
end Step16Joint
