import XuGap.MagneticScales

/-!
# One magnetic patch and the unrestricted chiral integral
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Matrix
open scoped ComplexOrder Matrix

variable {X K : Type*} [MeasurableSpace X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The microscopic and tag integrations at one held terminal link
configuration. The positive measure includes the common compensation.
p is the reduced Pfaffian, u the single real source weight. -/
structure FineSlice where
  Ω : Type
  space : MeasurableSpace Ω
  measure : Measure Ω
  X : Type
  sites : MeasurableSpace X
  K : Type
  group : NormedAddCommGroup K
  scalar : InnerProductSpace ℂ K
  mode : Ω → Option (PairedProfiles X K)
  p : Ω → ℝ
  u : Ω → ℝ
  positive : ∀ ω, 0 ≤ p ω

def FineSlice.coefficient (a : FineSlice) : ℝ :=
  letI := a.space
  letI := a.sites
  letI := a.group
  letI := a.scalar
  ∫ ω, finePair (a.mode ω) (a.p ω) (a.u ω) ∂a.measure

theorem FineSlice.sign (a : FineSlice) : 0 ≤ a.coefficient := by
  letI := a.space
  letI := a.sites
  letI := a.group
  letI := a.scalar
  exact integral_nonneg fun ω => finePair_sign (a.mode ω) (a.positive ω) (a.u ω)

variable [TopologicalSpace X] {T : SmoothPair X K} {S : MagneticScales}

/-- A lower bound on the stationary factor, the determinant bound,
and the relative error after removing them as in (9). -/
structure PatchExpansion (S : MagneticScales) (T : SmoothPair X K) (b : ℝ) where
  gauge : ℝ
  det : ℝ
  error : ℂ
  gauge_bound : S.gauge ≤ gauge
  det_bound : S.reduced ≤ det
  remainder : ‖error‖ ≤ T.minimum_f * T.minimum_g
  identity : b = gauge * det * S.weight * (T.value + error).re

theorem PatchExpansion.lower {b : ℝ} (a : PatchExpansion S T b) : S.patch T ≤ b := by
  have e : |a.error.re| ≤ T.minimum_f * T.minimum_g :=
    (Complex.abs_re_le_norm _).trans a.remainder
  have k : T.minimum_f * T.minimum_g ≤ (T.value + a.error).re := by
    rw [Complex.add_re]
    linarith only [T.lower,(abs_le.mp e).1]
  rw [a.identity]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right
      (mul_le_mul a.gauge_bound a.det_bound S.reduced_pos.le
        (S.gauge_pos.le.trans a.gauge_bound)) S.weight_pos.le)
    k (mul_pos T.minimum_f_pos T.minimum_g_pos).le
    (mul_nonneg (mul_nonneg (S.gauge_pos.le.trans a.gauge_bound)
      (S.reduced_pos.le.trans a.det_bound)) S.weight_pos.le)

/-- Both integrals are in original units. The one compensation u
is used for both, including the same bare constant. No pointwise
division by the vacuum density or the reduced determinant is made. -/
structure MagneticPatch (S : MagneticScales) (T : SmoothPair X K)
    (Z pair : ℝ) where
  Ω : Type
  space : MeasurableSpace Ω
  μ : Measure Ω
  haar : IsProbabilityMeasure μ
  good : Set Ω
  measurable : MeasurableSet good
  volume : S.volume ≤ μ.real good
  a : Ω → FineSlice
  finite : Integrable (fun U => (a U).coefficient) μ
  control : ∀ U ∈ good, PatchExpansion S T (a U).coefficient
  u : ℝ
  original : Real.exp (-u) * pair = ∫ U, (a U).coefficient ∂μ
  vacuum : 0 < Z
  upper : Real.exp (-u) * Z ≤ S.upper

variable {Z pair : ℝ} (a : MagneticPatch S T Z pair)

theorem MagneticPatch.undivided : S.numerator T ≤ Real.exp (-a.u) * pair := by
  letI := a.space
  letI := a.haar
  rw [a.original,← integral_add_compl a.measurable a.finite]
  have t := setIntegral_mono_on ((integrable_const (S.patch T)).integrableOn)
    a.finite.integrableOn a.measurable (fun U h => (a.control U h).lower)
  rw [setIntegral_const,smul_eq_mul] at t
  exact (mul_le_mul_of_nonneg_right a.volume (S.patch_pos T).le).trans
    (t.trans (le_add_of_nonneg_right (integral_nonneg (fun U => (a.a U).sign))))

include a in
theorem MagneticPatch.ratio : S.numerator T / S.upper ≤ pair / Z := by
  have h := div_le_div₀ ((S.numerator_pos T).le.trans a.undivided)
    a.undivided (mul_pos (Real.exp_pos _) a.vacuum) a.upper
  rwa [mul_div_mul_left _ _ (Real.exp_pos _).ne'] at h


#print axioms XuGap.FineSlice.sign
#print axioms XuGap.PatchExpansion.lower
#print axioms XuGap.MagneticPatch.undivided
#print axioms XuGap.MagneticPatch.ratio

end XuGap
