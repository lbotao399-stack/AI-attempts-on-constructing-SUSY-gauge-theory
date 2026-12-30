import FourierCoefficients
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Actual torus Fourier reconstruction of the compact joint test, with
continuous quotient proof via the compact closed-cell map. -/
open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Step16Joint

def openCube (d : ℕ) (a : Fin d → ℝ) : Set (Fin d → ℝ) :=
  (univ : Set (Fin d)).pi (fun i => Ioo (a i) (a i+1))

def halfCube (d : ℕ) (a : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Ioc (a i) (a i+1)}

def closedCube (d : ℕ) (a : Fin d → ℝ) : Set (Fin d → ℝ) :=
  (univ : Set (Fin d)).pi (fun i => Icc (a i) (a i+1))

def toTorus {d : ℕ} (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i => (x i : UnitAddCircle)

theorem continuous_toTorus (d : ℕ) : Continuous (@toTorus d) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

def torusRep {d : ℕ} (a : Fin d → ℝ) (x : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun i => (AddCircle.equivIoc (1 : ℝ) (a i) (x i) : ℝ)

theorem torusRep_mem_halfCube {d : ℕ} (a : Fin d → ℝ) (x : UnitAddTorus (Fin d)) :
    torusRep a x ∈ halfCube d a :=
  fun i => (AddCircle.equivIoc (1 : ℝ) (a i) (x i)).2

theorem torusRep_mem_closedCube {d : ℕ} (a : Fin d → ℝ) (x : UnitAddTorus (Fin d)) :
    torusRep a x ∈ closedCube d a := by
  intro i _
  exact ⟨(torusRep_mem_halfCube a x i).1.le, (torusRep_mem_halfCube a x i).2⟩

theorem toTorus_rep {d : ℕ} (a : Fin d → ℝ) (x : UnitAddTorus (Fin d)) :
    toTorus (torusRep a x) = x := by
  funext i
  exact AddCircle.coe_equivIoc

theorem torusRep_eq_of_mem_halfCube {d : ℕ} (a : Fin d → ℝ) (x : Fin d → ℝ)
    (hx : x ∈ halfCube d a) :
    torusRep a (toTorus x) = x := by
  funext i
  exact AddCircle.equivIoc_coe_of_mem (hx i)

theorem torusRep_eq_upper_of_lower {d : ℕ} (a x : Fin d → ℝ) (i : Fin d)
    (h : x i = a i) : torusRep a (toTorus x) i = a i+1 := by
  unfold torusRep toTorus
  rw [h, ← AddCircle.coe_add_period (1 : ℝ) (a i)]
  exact AddCircle.equivIoc_coe_of_mem ⟨by linarith, le_rfl⟩

theorem compact_closedCube {d : ℕ} (a : Fin d → ℝ) : IsCompact (closedCube d a) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

/-- Half-open representative may jump at seams, but the test vanishes
on both endpoints of every seam, so its entire pullback is continuous. -/
theorem torusRep_comp_eq_on_closedCube {d : ℕ} (a : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ)
    (hs : tsupport f ⊆ openCube d a) (x : Fin d → ℝ) (hx : x ∈ closedCube d a) :
    f (torusRep a (toTorus x)) = f x := by
  by_cases hhalf : x ∈ halfCube d a
  · rw [torusRep_eq_of_mem_halfCube a x hhalf]
  · have hex : ∃ i, x i = a i := by
      by_contra hn
      push Not at hn
      apply hhalf
      intro i
      exact ⟨lt_of_le_of_ne (hx i (mem_univ i)).1 (Ne.symm (hn i)), (hx i (mem_univ i)).2⟩
    obtain ⟨i, hi⟩ := hex
    have h1 : f x = 0 := by
      apply Function.notMem_support.mp
      intro hmem
      have hc := hs (subset_tsupport f hmem) i (mem_univ i)
      rw [hi] at hc
      exact (lt_irrefl _ hc.1)
    have h2 : f (torusRep a (toTorus x)) = 0 := by
      apply Function.notMem_support.mp
      intro hmem
      have hc := hs (subset_tsupport f hmem) i (mem_univ i)
      rw [torusRep_eq_upper_of_lower a x i hi] at hc
      exact (lt_irrefl _ hc.2)
    rw [h1, h2]

theorem continuous_torusRep_comp {d : ℕ} (a : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ)
    (hf : Continuous f) (hs : tsupport f ⊆ openCube d a) :
    Continuous (fun x : UnitAddTorus (Fin d) => f (torusRep a x)) := by
  let q : closedCube d a → UnitAddTorus (Fin d) := fun x => toTorus x.1
  letI : CompactSpace (closedCube d a) := isCompact_iff_compactSpace.mp (compact_closedCube a)
  have hsurj : Function.Surjective q := fun x =>
    ⟨⟨torusRep a x, torusRep_mem_closedCube a x⟩, toTorus_rep a x⟩
  have hq : Continuous q := (continuous_toTorus d).comp continuous_subtype_val
  rw [ (Topology.IsQuotientMap.of_surjective_continuous hsurj hq).continuous_iff ]
  have heq : (fun x : UnitAddTorus (Fin d) => f (torusRep a x)) ∘ q =
      fun x : closedCube d a => f x.1 := by
    funext x
    exact torusRep_comp_eq_on_closedCube a f hs x.1 x.2
  rw [heq]
  exact hf.comp continuous_subtype_val

def torusLift {d : ℕ} (a : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ)
    (hf : Continuous f) (hs : tsupport f ⊆ openCube d a) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ⟨fun x => f (torusRep a x), continuous_torusRep_comp a f hf hs⟩

theorem torusLift_eq_on_halfCube {d : ℕ} (a : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ)
    (hf : Continuous f) (hs : tsupport f ⊆ openCube d a)
    (x : Fin d → ℝ) (hx : x ∈ halfCube d a) :
    torusLift a f hf hs (toTorus x) = f x := by
  change f (torusRep a (toTorus x)) = f x
  rw [torusRep_eq_of_mem_halfCube a x hx]

/-- Exact phase identity, with the analysis coefficient's negative
frequency and synthesis character's positive frequency. -/
theorem mFourier_eq_cubePhase {d : ℕ} (n : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier (-n) (toTorus x) = cubePhase d n x := by
  unfold UnitAddTorus.mFourier cubePhase toTorus
  simp only [ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
  apply Finset.prod_congr rfl
  intro i _
  unfold phase lambda
  congr 1
  push_cast
  ring

theorem mFourierCoeff_eq_cubeCoeff {d : ℕ} (a : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ)
    (hf : Continuous f) (hs : tsupport f ⊆ openCube d a)
    (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusLift a f hf hs) n = cubeCoeff d a n f := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ a, cubeCoeff, cubeMeasure_eq_restrict]
  apply integral_congr_ae
  have hm : MeasurableSet (halfCube d a) := by
    rw [show halfCube d a = ⋂ i, (fun x : Fin d → ℝ => x i) ⁻¹' Ioc (a i) (a i + 1) by ext x; simp [halfCube]]
    exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) measurableSet_Ioc)
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [show (fun i => (x i : UnitAddCircle)) = toTorus x from rfl,
    torusLift_eq_on_halfCube a f hf hs x hx, mFourier_eq_cubePhase, smul_eq_mul]

theorem hasSum_torusLift {d : ℕ} (a : Fin (d+1) → ℝ) (f : (Fin (d+1) → ℝ) → ℂ)
    (hf : ContDiff ℝ ((d+1)+2 : ℕ) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ openCube (d+1) a)
    (x : Fin (d+1) → ℝ) (hx : x ∈ closedCube (d+1) a) :
    HasSum (fun n : Fin (d+1) → ℤ => cubeCoeff (d+1) a n f * cubePhase (d+1) (-n) x) (f x) := by
  have heq : UnitAddTorus.mFourierCoeff (torusLift a f hf.continuous hs) =
      fun n => cubeCoeff (d+1) a n f := funext (mFourierCoeff_eq_cubeCoeff a f hf.continuous hs)
  have h0 : Summable (UnitAddTorus.mFourierCoeff (torusLift a f hf.continuous hs)) := by
    rw [heq]
    exact summable_cubeCoeff_compact a f hf hc hs
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable h0 (toTorus x)
  have hphase : ∀ n : Fin (d+1) → ℤ,
      UnitAddTorus.mFourier n (toTorus x) = cubePhase (d+1) (-n) x := by
    intro n
    simpa only [neg_neg] using mFourier_eq_cubePhase (-n) x
  rw [show torusLift a f hf.continuous hs (toTorus x) = f x from
    torusRep_comp_eq_on_closedCube a f hs x hx] at h
  simpa only [heq, hphase, smul_eq_mul] using h

#print axioms continuous_torusRep_comp
#print axioms mFourier_eq_cubePhase
#print axioms mFourierCoeff_eq_cubeCoeff
#print axioms hasSum_torusLift

/-- Smooth lower and upper cutoffs for a unit coordinate interval. -/
def cellCutoff (a δ t : ℝ) : ℂ :=
  ((Real.smoothTransition ((t-a)/δ) *
    Real.smoothTransition ((a+1-t)/δ) : ℝ) : ℂ)

theorem cellCutoff_smooth {r : ℕ} (a δ : ℝ) : ContDiff ℝ r (cellCutoff a δ) := by
  unfold cellCutoff
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)

theorem cellCutoff_zero (a δ t : ℝ) (hδ : 0 < δ)
    (ht : t ≤ a ∨ a+1 ≤ t) : cellCutoff a δ t = 0 := by
  unfold cellCutoff
  rcases ht with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : t-a ≤ 0) hδ.le), zero_mul, Complex.ofReal_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : a+1-t ≤ 0) hδ.le), mul_zero, Complex.ofReal_zero]

theorem cellCutoff_one (a δ t : ℝ) (hδ : 0 < δ)
    (htL : a+δ ≤ t) (htR : t ≤ a+1-δ) : cellCutoff a δ t = 1 := by
  unfold cellCutoff
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by linarith)), one_mul, Complex.ofReal_one]

def jointCutoff (d : ℕ) (a : Fin d → ℝ) (δ : ℝ) (x : Fin d → ℝ) : ℂ :=
  ∏ i, cellCutoff (a i) δ (x i)

theorem jointCutoff_smooth {r : ℕ} (d : ℕ) (a : Fin d → ℝ) (δ : ℝ) :
    ContDiff ℝ r (jointCutoff d a δ) := by
  unfold jointCutoff
  apply contDiff_prod
  intro i _
  exact (cellCutoff_smooth (a i) δ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff

theorem jointCutoff_zero_outside {d : ℕ} (a : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (x : Fin d → ℝ) (hx : x ∉ closedCube d a) : jointCutoff d a δ x = 0 := by
  classical
  have h : ∃ i, x i ≤ a i ∨ a i+1 ≤ x i := by
    by_contra hn
    push Not at hn
    apply hx
    intro i _
    exact ⟨(hn i).1.le, (hn i).2.le⟩
  obtain ⟨i, hi⟩ := h
  unfold jointCutoff
  exact Finset.prod_eq_zero (Finset.mem_univ i) (cellCutoff_zero (a i) δ (x i) hδ hi)

theorem jointCutoff_compact {d : ℕ} (a : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (jointCutoff d a δ) := by
  apply HasCompactSupport.of_support_subset_isCompact (compact_closedCube a)
  intro x hx
  by_contra h
  exact hx (jointCutoff_zero_outside a δ hδ x h)

theorem jointCutoff_one {d : ℕ} (a : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (x : Fin d → ℝ) (hx : ∀ i, a i+δ ≤ x i ∧ x i ≤ a i+1-δ) :
    jointCutoff d a δ x = 1 := by
  unfold jointCutoff
  simp only [cellCutoff_one _ _ _ hδ (hx _).1 (hx _).2, Finset.prod_const_one]

/-- Actual compact synthesis profiles, with product cutoff factorization. -/
def cutoffMode (d : ℕ) (a : Fin d → ℝ) (δ : ℝ) (n : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  jointCutoff d a δ x * cubePhase d (-n) x

theorem cutoffMode_factor {d : ℕ} (a : Fin d → ℝ) (δ : ℝ) (n : Fin d → ℤ) (x : Fin d → ℝ) :
    cutoffMode d a δ n x = ∏ i, cellCutoff (a i) δ (x i) *
      phase (2 * Real.pi * (n i : ℝ)) (x i) := by
  unfold cutoffMode jointCutoff cubePhase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.neg_apply, Int.cast_neg]
  congr 2
  ring

theorem hasSum_cutoffModes {d : ℕ} (a : Fin (d+1) → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (f : (Fin (d+1) → ℝ) → ℂ)
    (hf : ContDiff ℝ ((d+1)+2 : ℕ) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ openCube (d+1) a)
    (hsmall : ∀ x ∈ Function.support f, ∀ i, a i+δ ≤ x i ∧ x i ≤ a i+1-δ)
    (x : Fin (d+1) → ℝ) :
    HasSum (fun n : Fin (d+1) → ℤ => cubeCoeff (d+1) a n f * cutoffMode (d+1) a δ n x) (f x) := by
  by_cases hx : x ∈ closedCube (d+1) a
  · have h := (hasSum_torusLift a f hf hc hs x hx).mul_left (jointCutoff (d+1) a δ x)
    have heq : jointCutoff (d+1) a δ x * f x = f x := by
      by_cases hmem : x ∈ Function.support f
      · rw [jointCutoff_one a δ hδ x (hsmall x hmem), one_mul]
      · rw [Function.notMem_support.mp hmem, mul_zero]
    rw [heq] at h
    simpa only [cutoffMode, mul_left_comm] using h
  · have hzero := jointCutoff_zero_outside a δ hδ x hx
    have hfzero : f x = 0 := by
      apply Function.notMem_support.mp
      intro hmem
      apply hx
      intro i _
      exact ⟨(hs (subset_tsupport f hmem) i (mem_univ i)).1.le,
        (hs (subset_tsupport f hmem) i (mem_univ i)).2.le⟩
    simp [cutoffMode, hzero, hfzero]

#print axioms cellCutoff_smooth
#print axioms jointCutoff_compact
#print axioms cutoffMode_factor
#print axioms hasSum_cutoffModes

theorem phase_smooth {r : ℕ} (ω : ℝ) : ContDiff ℝ r (phase ω) := by
  unfold phase
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem phase_iteratedDeriv (r : ℕ) (ω : ℝ) :
    iteratedDeriv r (phase ω) = fun t => (lambda ω)^r * phase ω t := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [((phase_hasDerivAt ω x).const_mul ((lambda ω)^r)).deriv, pow_succ, mul_assoc]

theorem phase_one_fderiv_norm (r : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ r (phase 1) t‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, phase_iteratedDeriv, norm_mul,
    norm_pow, lambda_norm, phase_norm, abs_one, one_pow, one_mul]

def frequencyCLM {d : ℕ} (n : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, (2 * Real.pi * (n i : ℝ)) • (ContinuousLinearMap.proj i)

theorem frequencyCLM_apply {d : ℕ} (n : Fin d → ℤ) (x : Fin d → ℝ) :
    frequencyCLM n x = ∑ i, 2 * Real.pi * (n i : ℝ) * x i := by
  simp [frequencyCLM]

theorem positivePhase_eq_comp {d : ℕ} (n : Fin d → ℤ) :
    cubePhase d (-n) = phase 1 ∘ frequencyCLM n := by
  funext x
  unfold cubePhase phase lambda Function.comp
  rw [frequencyCLM_apply]
  push_cast
  simp only [Pi.neg_apply, Int.cast_neg, one_mul]
  rw [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ring

theorem frequencyCLM_norm_bound {d : ℕ} (n : Fin d → ℤ) :
    ‖frequencyCLM n‖ ≤ (2 * Real.pi * (d : ℝ)) * ((radius n : ℝ)+1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [frequencyCLM_apply]
  calc
    _ ≤ ∑ i, ‖2 * Real.pi * (n i : ℝ) * x i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, 2 * Real.pi * ((radius n : ℝ)+1) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (n i).natAbs ≤ radius n := Finset.le_sup (f := fun j => (n j).natAbs) (Finset.mem_univ i)
      have hi' : |(n i : ℝ)| ≤ (radius n : ℝ)+1 := by
        have hc : (((n i).natAbs : ℕ) : ℝ) = |(n i : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [← hc]
        have hcast : ((n i).natAbs : ℝ) ≤ (radius n : ℝ) := by exact_mod_cast hi
        linarith
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hi' (by positivity))
        (norm_le_pi_norm x i) (norm_nonneg _) (by positivity)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem positivePhase_smooth {d r : ℕ} (n : Fin d → ℤ) :
    ContDiff ℝ r (cubePhase d (-n)) := by
  rw [positivePhase_eq_comp]
  exact (phase_smooth 1).comp (frequencyCLM n).contDiff

theorem positivePhase_deriv_bound {d : ℕ} (n : Fin d → ℤ) (r : ℕ) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ r (cubePhase d (-n)) x‖ ≤
      ((2 * Real.pi * (d : ℝ)) * ((radius n : ℝ)+1))^r := by
  rw [positivePhase_eq_comp, (frequencyCLM n).iteratedFDeriv_comp_right (phase_smooth (r := r) 1) x le_rfl]
  calc
    _ ≤ ‖iteratedFDeriv ℝ r (phase 1) (frequencyCLM n x)‖ *
      ∏ i : Fin r, ‖frequencyCLM n‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖frequencyCLM n‖^r := by simp [phase_one_fderiv_norm]
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (frequencyCLM_norm_bound n) _

#print axioms phase_iteratedDeriv
#print axioms positivePhase_eq_comp
#print axioms frequencyCLM_norm_bound
#print axioms positivePhase_deriv_bound

theorem cutoffMode_smooth {d r : ℕ} (a : Fin d → ℝ) (δ : ℝ) (n : Fin d → ℤ) :
    ContDiff ℝ r (cutoffMode d a δ n) :=
  (jointCutoff_smooth d a δ).mul (positivePhase_smooth n)

/-- A uniform bound for all finitely many cutoff derivatives. -/
theorem jointCutoff_deriv_bounds {d : ℕ} (a : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k : ℕ), k ≤ m → ∀ x, ‖iteratedFDeriv ℝ k (jointCutoff d a δ) x‖ ≤ B := by
  have h : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ k (jointCutoff d a δ) x‖ ≤ B := by
    intro k
    exact compact_support_global_bound
      ((jointCutoff_smooth (r := k) d a δ).continuous_iteratedFDeriv le_rfl)
      ((jointCutoff_compact a δ hδ).iteratedFDeriv k (𝕜 := ℝ))
  choose B hB hbound using h
  refine ⟨∑ k ∈ Finset.range (m+1), B k, Finset.sum_nonneg (fun k _ => hB k), ?_⟩
  intro k hk x
  exact (hbound k x).trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (by omega)))

/-- Uniform polynomial bound for all derivatives through m of the
actual product-cutoff Fourier profile. No assumed frequency growth. -/
theorem cutoffMode_deriv_bounds {d : ℕ} (a : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), k ≤ m → ∀ n x,
      ‖iteratedFDeriv ℝ k (cutoffMode d a δ n) x‖ ≤ C * ((radius n : ℝ)+1)^m := by
  obtain ⟨B,hB,hbound⟩ := jointCutoff_deriv_bounds a δ hδ m
  let Q := max 1 (2 * Real.pi * (d : ℝ))
  have hQ : 1 ≤ Q := le_max_left _ _
  refine ⟨B * (2:ℝ)^m * Q^m, by positivity, ?_⟩
  intro k hk n x
  let P := (radius n : ℝ)+1
  have hP : 1 ≤ P := by dsimp [P]; linarith [Nat.cast_nonneg (α := ℝ) (radius n)]
  have hPhase : ∀ i : ℕ, i ≤ m → ‖iteratedFDeriv ℝ i (cubePhase d (-n)) x‖ ≤ Q^m * P^m := by
    intro i hi
    calc
      _ ≤ ((2 * Real.pi * (d : ℝ)) * P)^i := positivePhase_deriv_bound n i x
      _ ≤ (Q*P)^i := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) _
      _ ≤ (Q*P)^m := pow_le_pow_right₀ (by nlinarith [mul_nonneg (show 0 ≤ Q-1 by linarith) (show 0 ≤ P-1 by linarith)]) hi
      _ = _ := mul_pow _ _ _
  unfold cutoffMode
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (jointCutoff d a δ) x‖ *
      ‖iteratedFDeriv ℝ (k-i) (cubePhase d (-n)) x‖ :=
      norm_iteratedFDeriv_mul_le (jointCutoff_smooth (r := k) d a δ) (positivePhase_smooth n) x le_rfl
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * B * (Q^m * P^m) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound i (by have := Finset.mem_range.mp hi; omega) x) (by positivity))
        (hPhase (k-i) (by omega)) (norm_nonneg _) (by positivity)
    _ = B * (2:ℝ)^k * Q^m * P^m := by
      simp_rw [mul_assoc, ← Finset.sum_mul]
      rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      have hpow : (2:ℝ)^k ≤ 2^m := pow_le_pow_right₀ (by norm_num) hk
      gcongr

theorem cutoffTerm_deriv_bound {d : ℕ} (a : Fin d → ℝ) (δ : ℝ) (f : (Fin d → ℝ) → ℂ)
    (n : Fin d → ℤ) (k : ℕ) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ k (fun x => cubeCoeff d a n f * cutoffMode d a δ n x) x‖ ≤
      ‖cubeCoeff d a n f‖ * ‖iteratedFDeriv ℝ k (cutoffMode d a δ n) x‖ := by
  let L := ContinuousLinearMap.mul ℝ ℂ (cubeCoeff d a n f)
  have hL : ‖L‖ ≤ ‖cubeCoeff d a n f‖ :=
    ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) (fun x => by change ‖cubeCoeff d a n f * x‖ ≤ _; rw [norm_mul])
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (cutoffMode d a δ n) x‖ :=
      L.norm_iteratedFDeriv_comp_left (cutoffMode_smooth (r := k) a δ n).contDiffAt le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- Uniform derivative convergence of actual compact synthesis sum
in every prescribed finite order, using the weighted coefficient
summability and Mathlib's smooth-series differentiation theorem. -/
theorem cutoffFourier_uniform_jets {d : ℕ} (a : Fin (d+1) → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (f : (Fin (d+1) → ℝ) → ℂ) (m : ℕ)
    (hf : ContDiff ℝ (m+(d+1)+2 : ℕ) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ openCube (d+1) a)
    (hsmall : ∀ x ∈ Function.support f, ∀ i, a i+δ ≤ x i ∧ x i ≤ a i+1-δ)
    (k : ℕ) (hk : k ≤ m) :
    TendstoUniformly (fun t : Finset (Fin (d+1) → ℤ) => fun x =>
      iteratedFDeriv ℝ k (fun y => ∑ n ∈ t, cubeCoeff (d+1) a n f * cutoffMode (d+1) a δ n y) x)
      (iteratedFDeriv ℝ k f) atTop := by
  let g := fun n : Fin (d+1) → ℤ => fun x => cubeCoeff (d+1) a n f * cutoffMode (d+1) a δ n x
  have hg : ∀ n, ContDiff ℝ m (g n) := fun n => contDiff_const.mul (cutoffMode_smooth a δ n)
  obtain ⟨C,hC,hbound⟩ := cutoffMode_deriv_bounds a δ hδ m
  let u := fun n : Fin (d+1) → ℤ => C * (((radius n : ℝ)+1)^m * ‖cubeCoeff (d+1) a n f‖)
  have hu : Summable u := (summable_weighted_cubeCoeff_compact a f m hf hc hs).mul_left C
  have hb : ∀ (j : ℕ), j ≤ m → ∀ n x, ‖iteratedFDeriv ℝ j (g n) x‖ ≤ u n := by
    intro j hj n x
    calc
      _ ≤ ‖cubeCoeff (d+1) a n f‖ * ‖iteratedFDeriv ℝ j (cutoffMode (d+1) a δ n) x‖ :=
        cutoffTerm_deriv_bound a δ f n j x
      _ ≤ ‖cubeCoeff (d+1) a n f‖ * (C * ((radius n : ℝ)+1)^m) :=
        mul_le_mul_of_nonneg_left (hbound j hj n x) (norm_nonneg _)
      _ = u n := by unfold u; ring
  have hseries : (fun x => ∑' n, g n x) = f := by
    funext x
    exact (hasSum_cutoffModes a δ hδ f (hf.of_le (by exact_mod_cast (show d+1+2 ≤ m+(d+1)+2 by omega))) hc hs hsmall x).tsum_eq
  have hderiv : (fun x => ∑' n, iteratedFDeriv ℝ k (g n) x) = iteratedFDeriv ℝ k f := by
    funext x
    rw [← hseries]
    symm
    exact iteratedFDeriv_tsum_apply (N := (m : ℕ∞)) hg (v := fun _ => u) (fun _ _ => hu)
      (fun j n x hj => hb j (by exact_mod_cast hj) n x) (by exact_mod_cast hk) x
  have ht := tendstoUniformly_tsum hu (hb k hk)
  rw [hderiv] at ht
  have he : (fun t : Finset (Fin (d+1) → ℤ) => fun x =>
      iteratedFDeriv ℝ k (fun y => ∑ n ∈ t, g n y) x) =
      fun t x => ∑ n ∈ t, iteratedFDeriv ℝ k (g n) x := by
    funext t x
    rw [iteratedFDeriv_sum (fun n _ => (hg n).of_le (by exact_mod_cast hk))]
    simp
  rw [← he] at ht
  exact ht

#print axioms cutoffMode_deriv_bounds
#print axioms cutoffTerm_deriv_bound
#print axioms cutoffFourier_uniform_jets

/-- The coordinate blocks are the precise flattening used by the joint
test space: four physical coordinates for each position. -/
def positionBlock {p : ℕ} {α : Type*} (x : Fin (4*p) → α) (j : Fin p) : Fin 4 → α :=
  fun i => x (finProdFinEquiv (i,j))

theorem cutoffMode_position_factor {p : ℕ} (a : Fin (4*p) → ℝ) (δ : ℝ)
    (n : Fin (4*p) → ℤ) (x : Fin (4*p) → ℝ) :
    cutoffMode (4*p) a δ n x =
      ∏ j, cutoffMode 4 (positionBlock a j) δ (positionBlock n j) (positionBlock x j) := by
  simp only [cutoffMode_factor, positionBlock]
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin 4 × Fin p ≃ Fin (4*p))]
  rw [Fintype.prod_prod_type]
  exact Finset.prod_comm

theorem positionBlock_radius_le {p : ℕ} (n : Fin (4*p) → ℤ) (j : Fin p) :
    radius (positionBlock n j) ≤ radius n := by
  unfold radius
  apply Finset.sup_le
  intro i _
  exact Finset.le_sup (f := fun i => (n i).natAbs) (Finset.mem_univ (finProdFinEquiv (i,j)))

/-- Product of the individual position profile jet norms. This is
the source's exact p*s exponent rather than a single joint jet bound
silently substituted for the product estimate (s=D+1+ceil Δ). -/
theorem positionProfile_product_bound {p : ℕ} (a : Fin (4*p) → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (s : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : Fin (4*p) → ℤ) (x : Fin (4*p) → ℝ) (k : Fin p → ℕ),
      (∀ j, k j ≤ s) →
      (∏ j, ‖iteratedFDeriv ℝ (k j) (cutoffMode 4 (positionBlock a j) δ (positionBlock n j)) (positionBlock x j)‖)
      ≤ B * ((radius n : ℝ)+1)^(p*s) := by
  have hj := fun j : Fin p => cutoffMode_deriv_bounds (positionBlock a j) δ hδ s
  choose C hC hbound using hj
  let B := ∏ j, C j
  have hB : 0 ≤ B := Finset.prod_nonneg (fun j _ => hC j)
  refine ⟨B,hB,?_⟩
  intro n x k hk
  calc
    _ ≤ ∏ j, C j * ((radius n : ℝ)+1)^s := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro j _
      apply (hbound j (k j) (hk j) (positionBlock n j) (positionBlock x j)).trans
      apply mul_le_mul_of_nonneg_left _ (hC j)
      apply pow_le_pow_left₀ (by positivity)
      have hh : (radius (positionBlock n j) : ℝ) ≤ (radius n : ℝ) := by exact_mod_cast positionBlock_radius_le n j
      linarith
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [B, ← pow_mul, Nat.mul_comm s p]

/-- Joined finite signed evaluation theorem: actual coefficient decay
and actual pointwise compact synthesis are discharged. The remaining
hypothesis is the physical bound on the product cutoff profile. -/
theorem finiteEval_actual_fourier_bound {I : Type*} [Fintype I] {d : ℕ}
    (p : I → (Fin (d+1) → ℝ)) (w : I → ℂ)
    (a : Fin (d+1) → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (f : (Fin (d+1) → ℝ) → ℂ) (m : ℕ)
    (hf : ContDiff ℝ (m+(d+1)+2 : ℕ) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ openCube (d+1) a)
    (hsmall : ∀ x ∈ Function.support f, ∀ i, a i+δ ≤ x i ∧ x i ≤ a i+1-δ)
    (M0 Mr B : ℝ) (hMr : 0 ≤ Mr) (hB : 0 ≤ B)
    (hM0 : ∀ x, ‖f x‖ ≤ M0)
    (hMr' : ∀ x, ‖iteratedFDeriv ℝ (m+(d+1)+2) f x‖ ≤ Mr)
    (hprofile : ∀ n : Fin (d+1) → ℤ, ‖∑ i, w i * cutoffMode (d+1) a δ n (p i)‖ ≤
      B * ((radius n : ℝ)+1)^m) :
    ‖∑ i, w i * f (p i)‖ ≤ max M0 (Mr / Real.pi^(m+(d+1)+2)) * B * (2 * (2:ℝ)^(d+1)) := by
  have hA : 0 ≤ max M0 (Mr / Real.pi^(m+(d+1)+2)) :=
    (div_nonneg hMr (by positivity)).trans (le_max_right _ _)
  refine finiteEval_fourier_bound p w (d+1) m (fun n => cubeCoeff (d+1) a n f) (cutoffMode (d+1) a δ) f
    hA hB (fun n => cubeCoeff_bound_compact a n f hf hc hs M0 Mr hMr hM0 hMr') hprofile ?_
  intro i
  exact hasSum_cutoffModes a δ hδ f (hf.of_le (by exact_mod_cast (show d+1+2 ≤ m+(d+1)+2 by omega))) hc hs hsmall (p i)

#print axioms cutoffMode_position_factor
#print axioms positionBlock_radius_le
#print axioms positionProfile_product_bound
#print axioms finiteEval_actual_fourier_bound
end Step16Joint
