import ChiralSmear.Integrable

/-! The exact contact at a repeated label, the massless normalization, and the original four-row integral. Complex profiles require no reflection or conjugation here. -/
namespace XuGap.ChiralSmear
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 MeasureTheory
open PlusQuartet (joint weight)
variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
local notation "J" => Site r.geometry.n × Fin 3
local notation "β" => r.beta
local notation "λ₀" => gaugeDensity r.beta U
local notation "V" => denominator (n:=r.geometry.n) r.beta 0
local notation "L" => linkMeasure r.geometry.n
local notation "a" => r.spacing
local notation "d" => ChiralQuartet.diagonal U
variable (Z : ℝ) (f g : Site r.geometry.n → ℂ)
variable (i j : Site r.geometry.n × Fin 3)

def mass (i j : Site r.geometry.n × Fin 3) : ℝ := ∫ A, joint r A i j ∂L

theorem mass_nonneg : 0 ≤ mass r i j :=
  integral_nonneg fun A => (PlusQuartet.upper r A i j).1

theorem partition :
    ((∫ A : r.gaugeConfig, ModeProduct.density β A 0 ∂L : ℝ):ℂ) = V := by
  rw [← integral_complex_ofReal,denominator]
  exact integral_congr_ae (Filter.Eventually.of_forall fun A =>
    (ChiralQuartet.vacuum_weight β A r.geometry.lower r.geometry.even).symm)

theorem real_vacuum : (((V).re : ℝ):ℂ) = V :=
  Complex.conj_eq_iff_re.mp (by rw [← partition,Complex.conj_ofReal])

theorem integrable_observed :
    Integrable (fun A : r.gaugeConfig =>
      (gaugeDensity β A : ℂ) * ChiralQuartet.observed A i j) L := by
  by_cases h : i = j
  · subst j
    have e (A : r.gaugeConfig) : (gaugeDensity β A:ℂ) * ChiralQuartet.observed A i i =
        -(ModeProduct.density β A 0:ℂ) :=
      ChiralQuartet.repeat_pair β A r.geometry.lower r.geometry.even r.beta_nonneg i
    simp_rw [e]
    exact (ModeProduct.integrable β 0).ofReal.neg
  simp_rw [fun A => PlusQuartet.law r A i j h]
  exact (integrable_joint r i j).ofReal

theorem read_observed :
    (∫ A : r.gaugeConfig, (gaugeDensity β A : ℂ) * ChiralQuartet.observed A i j ∂L) =
    (mass r i j:ℂ) - (if i = j then V else 0) := by
  by_cases h : i = j
  · subst j
    have e (A : r.gaugeConfig) : (gaugeDensity β A:ℂ) * ChiralQuartet.observed A i i =
        -(ModeProduct.density β A 0:ℂ) :=
      ChiralQuartet.repeat_pair β A r.geometry.lower r.geometry.even r.beta_nonneg i
    simp_rw [e,mass,fun A => PlusQuartet.diagonal_zero r A i]
    rw [integral_zero,integral_neg,integral_complex_ofReal,partition,if_pos True.intro,
      Complex.ofReal_zero,zero_sub]
  simp_rw [fun A => PlusQuartet.law r A i j h]
  rw [if_neg h,sub_zero,integral_complex_ofReal]
  rfl

def correlation := expect β 0 (fun A : r.gaugeConfig => plusA r Z f A * plusA r Z g A)

theorem formula :
    correlation r Z f g = ((a:ℂ)*Z)^2 *
      (∑ i : J, ∑ j : J, f i.1*g j.1 * ((mass r i j:ℂ) - if i = j then V else 0)) / V := by
  unfold correlation expect
  simp_rw [fun A => marked r A Z f g]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => (integrable_observed r i j).const_mul (f i.1*g j.1)))]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (integrable_observed r i j).const_mul (f i.1*g j.1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,read_observed]

end

/-! Real nonnegative disjoint tests on the original A regulator. The lower test uses exactly the spacing, renormalization factor and massless vacuum of A. -/
section
open ActualFiniteSU2OverlapU01 MeasureTheory
open PlusQuartet (joint weight)
variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
local notation "J" => Site r.geometry.n × Fin 3
local notation "β" => r.beta
local notation "λ₀" => gaugeDensity r.beta U
local notation "V" => denominator (n:=r.geometry.n) r.beta 0
local notation "L" => linkMeasure r.geometry.n
local notation "a" => r.spacing
local notation "d" => ChiralQuartet.diagonal U
variable (Z : ℝ) (f g : Site r.geometry.n → ℂ)
variable (φ χ : Site r.geometry.n → ℝ)
local notation "F" => (fun x => (φ x : ℂ))
local notation "G" => (fun x => (χ x : ℂ))

def window := ∑ i : J, ∑ j : J, φ i.1*χ j.1 * mass r i j

theorem window_nonneg (hφ : ∀ x, 0 ≤ φ x) (hχ : ∀ x, 0 ≤ χ x) : 0 ≤ window r φ χ :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hφ _) (hχ _)) (mass_nonneg r i j)

theorem real_disjoint (h : ∀ x, φ x * χ x = 0) :
    correlation r Z F G = (((a*Z)^2 * window r φ χ / (V).re:ℝ):ℂ) := by
  rw [formula,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_mul,
    real_vacuum,window,Complex.ofReal_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul,← Complex.ofReal_mul]
  by_cases e : i = j
  · subst j
    rw [h,Complex.ofReal_zero,zero_mul,zero_mul]
  rw [if_neg e,sub_zero]

theorem real_nonneg (h : ∀ x, φ x * χ x = 0) (hφ : ∀ x, 0 ≤ φ x) (hχ : ∀ x, 0 ≤ χ x) :
    0 ≤ (correlation r Z F G).re ∧ (correlation r Z F G).im = 0 := by
  rw [real_disjoint r Z φ χ h,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨div_nonneg (mul_nonneg (sq_nonneg _) (window_nonneg r φ χ hφ hχ))
    (actualU2_original_denominator_positive r).le,rfl⟩

theorem margin (h : ∀ x, φ x * χ x = 0) (δ : ℝ) :
    δ ≤ (correlation r Z F G).re ↔ δ * (V).re ≤ (a*Z)^2 * window r φ χ := by
  rw [real_disjoint r Z φ χ h,Complex.ofReal_re]
  exact le_div_iff₀ (actualU2_original_denominator_positive r)

theorem lower (δ : ℝ) (hφ : ∀ x, 0 ≤ φ x) (hχ : ∀ x, 0 ≤ χ x)
    (h : ∀ x, φ x * χ x = 0) :
    δ ≤ ‖correlation r Z F G‖ ↔ δ * (V).re ≤ (a*Z)^2 * window r φ χ := by
  have a0 := (real_nonneg r Z φ χ h hφ hχ).1
  rw [real_disjoint r Z φ χ h,Complex.ofReal_re] at a0
  rw [real_disjoint r Z φ χ h,Complex.norm_of_nonneg a0]
  exact le_div_iff₀ (actualU2_original_denominator_positive r)

end

end
end XuGap.ChiralSmear
#print axioms XuGap.ChiralSmear.mass
#print axioms XuGap.ChiralSmear.mass_nonneg
#print axioms XuGap.ChiralSmear.partition
#print axioms XuGap.ChiralSmear.real_vacuum
#print axioms XuGap.ChiralSmear.integrable_observed
#print axioms XuGap.ChiralSmear.read_observed
#print axioms XuGap.ChiralSmear.correlation
#print axioms XuGap.ChiralSmear.formula
#print axioms XuGap.ChiralSmear.window
#print axioms XuGap.ChiralSmear.window_nonneg
#print axioms XuGap.ChiralSmear.real_disjoint
#print axioms XuGap.ChiralSmear.real_nonneg
#print axioms XuGap.ChiralSmear.margin
#print axioms XuGap.ChiralSmear.lower
