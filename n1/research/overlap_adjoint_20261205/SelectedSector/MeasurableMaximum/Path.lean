import MeasurableMaximum.Full

/-! Translate between the original smeared gluino rows and unit row balls. The physical test norm is the lattice two-norm with its exact spacing power. -/
namespace XuGap.MeasurableMaximum
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 MeasureTheory Matrix
open OrderedBound (length)
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ}
local notation "I" => Slot n
local notation "N" => slotCount n
local notation "Y" => Fin k → Slot n → ℂ
open ActualU2GaugeMass Filter
variable [NeZero n] (β : ℝ) (lo : 2 ≤ n) (even : Even n)
    (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (P : Config n → Fin k → Op n)
    (F : Config n → Fin k → Slot n → ℂ)
    (U : Config n)
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => gaugeDensity β U
local notation "W" => fieldWord U masslessTuning k

def tests : Prop :=
  (∀ i, BareBound.BoundedRow (fun A => F A i)) ∧
  ∀ A, (∀ i, a^2 * length (F A i) ≤ 1) ∧ (∀ i, F A i ᵥ* P A i = F A i)

def request : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩ :=
  ⟨k,fun A i => smearedGluinoRow a (F A i)⟩

def integrand : ℂ :=
  (G : ℂ) * W (fun i => smearedGluinoRow a (F U i))

omit [NeZero n] in
theorem constant {f : Config n → Slot n → ℂ} (b : BareBound.BoundedRow f) (c : ℂ) :
    BareBound.BoundedRow (fun A => c • f A) := by
  obtain ⟨h,C,v⟩ := b
  refine ⟨fun j => measurable_const.mul (h j),‖c‖*C,fun A j => ?_⟩
  change ‖c * f A j‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (v A j) (norm_nonneg _)

omit [NeZero n] in
theorem to_unit (h : tests a P F) :
    (∀ i, length (((a^2:ℝ):ℂ) • F U i) ≤ 1) ∧
    (∀ i, (((a^2:ℝ):ℂ) • F U i) ᵥ* P U i = ((a^2:ℝ):ℂ) • F U i) := by
  refine ⟨fun i => ?_,fun i => by rw [smul_vecMul,(h.2 U).2]⟩
  change length (fun j => ((a^2:ℝ):ℂ) * F U i j) ≤ 1
  rw [OrderedBound.scalar,Complex.norm_of_nonneg (sq_nonneg _)]
  exact (h.2 U).1 i

theorem physical :
    integrand β a F U = ((Real.sqrt a ^ k : ℝ):ℂ) *
    ((G : ℂ) * W (fun i => ((a^2:ℝ):ℂ) • F U i)) := by
  have e : (fun i => smearedGluinoRow a (F U i)) =
      (fun i => (Real.sqrt a : ℂ) • (((a^2:ℝ):ℂ) • F U i)) := by
    funext i j
    rw [smearedGluinoRow,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      Complex.ofReal_mul,mul_comm _ (Real.sqrt a:ℂ),mul_assoc]
  rw [integrand,e,scale U _ (fun _ => (Real.sqrt a : ℂ)),Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow (Real.sqrt a),mul_left_comm]

omit [NeZero n] in
include ha in
theorem restore (b : ∀ i, BareBound.BoundedRow (fun A => F A i))
    (p : ∀ A, (∀ i, length (F A i) ≤ 1) ∧ (∀ i, F A i ᵥ* P A i = F A i)) :
    ∃ R, tests a P R ∧ ∀ A i, ((a^2:ℝ):ℂ) • R A i = F A i := by
  let c : ℂ := ((a^2:ℝ):ℂ)
  have d : c ≠ 0 := by exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ ha.ne')
  refine ⟨fun A i => c⁻¹ • F A i,⟨fun i => constant (b i) _,fun A =>
    ⟨fun i => ?_,fun i => by rw [smul_vecMul,(p A).2]⟩⟩,
    fun A i => smul_inv_smul₀ d _⟩
  change a^2 * length (fun j => c⁻¹ * F A i j) ≤ 1
  rw [OrderedBound.scalar,norm_inv,← mul_assoc,show ‖c‖ = a^2 from
    Complex.norm_of_nonneg (sq_nonneg _),mul_inv_cancel₀ (by positivity),one_mul]
  exact (p A).1 i

theorem literal :
    actualU1SourceFunctional _ (request β lo even a ha hβ F) =
      (∫ A, integrand β a F A ∂law) / denominator (n:=n) β masslessTuning := rfl

include lo even ha hβ in
theorem integrable (h : tests a P F) : Integrable (integrand β a F) law :=
  BlockNoise.request_integrable lo even a ha β hβ (request β lo even a ha hβ F)
    (fun i => constant (h.1 i) (((a^2*Real.sqrt a):ℝ):ℂ))

end

/-! One maximizing test family attains both integrals on every event. No gauge-dependent sign is discarded after integration. -/
section
open ActualFiniteSU2OverlapU01 MeasureTheory Matrix
open OrderedBound (length)
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ}
local notation "I" => Slot n
local notation "N" => slotCount n
local notation "Y" => Fin k → Slot n → ℂ
open ActualU2GaugeMass Filter
variable [NeZero n] (β : ℝ) (lo : 2 ≤ n) (even : Even n)
    (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (P : Config n → Fin k → Op n)
    (F : Config n → Fin k → Slot n → ℂ)
    (U : Config n)
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => gaugeDensity β U
local notation "W" => fieldWord U masslessTuning k
variable (w : Config n → ℝ)
    (m : ∀ A, ∀ R : Fin k → Slot n → ℂ, (∀ i, length (R i) ≤ 1) →
      (∀ i, R i ᵥ* P A i = R i) →
      ‖(gaugeDensity β A : ℂ) * fieldWord A masslessTuning k R‖ ≤ w A)
    (s : ∃ R : Config n → Fin k → Slot n → ℂ,
      (∀ i, BareBound.BoundedRow (fun A => R A i)) ∧
      ∀ A, (∀ i, length (R A i) ≤ 1) ∧ (∀ i, R A i ᵥ* P A i = R A i) ∧
        (gaugeDensity β A : ℂ) * fieldWord A masslessTuning k (R A) = (w A : ℂ))
    (b : ∀ A, 0 ≤ w A) (iw : Integrable w (linkMeasure n))
    (E : Set (Config n))
local notation "x" => (Real.sqrt a)^k
local notation "M" => (Real.sqrt a)^k * (∫ A in E, w A ∂linkMeasure n) /
    Complex.re (denominator (n:=n) β masslessTuning)

def variation := (∫ A in E, ‖integrand β a F A‖ ∂law) / Z

def signed := (∫ A in E, integrand β a F A ∂law) / denominator (n:=n) β masslessTuning

include lo even

theorem compare (A : Config n → ℂ) :
    ‖(∫ U in E, A U ∂law) / denominator (n:=n) β masslessTuning‖ ≤
      (∫ U in E, ‖A U‖ ∂law) / Z := by
  have h := BareBound.zero_mass β lo even
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_of_nonneg h.le]
  exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) h.le

include ha hβ m iw in
theorem bound (t : tests a P F) :
    variation β a F E ≤ M := by
  unfold variation
  rw [← integral_const_mul]
  refine div_le_div_of_nonneg_right
    (integral_mono (integrable β lo even a ha hβ P F t).norm.integrableOn
      (iw.const_mul x).integrableOn (fun A => ?_)) (BareBound.zero_mass β lo even).le
  rw [physical,norm_mul,Complex.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
  have p := to_unit a P F A t
  exact mul_le_mul_of_nonneg_left (m A _ p.1 p.2) (pow_nonneg (Real.sqrt_nonneg _) _)

omit lo even in
include ha s b in
theorem attained :
    ∃ R, tests a P R ∧ ∀ S : Set (Config n),
      variation β a R S = x * (∫ A in S, w A ∂law) / Z ∧
      signed β a R S = ((x * (∫ A in S, w A ∂law) / Z : ℝ) : ℂ) := by
  obtain ⟨T,u,e⟩ := s
  obtain ⟨R,c,d⟩ := restore a ha P T u (fun A => ⟨(e A).1,(e A).2.1⟩)
  have eq (A : Config n) : integrand β a R A = ((x * w A : ℝ) : ℂ) := by
    rw [physical,Complex.ofReal_mul]
    simp only [d,(e A).2.2]
  refine ⟨R,c,fun S => ⟨?_,?_⟩⟩
  · simp only [variation,eq,Complex.norm_of_nonneg
      (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (b _)),integral_const_mul]
  simp only [signed,eq,integral_complex_ofReal,integral_const_mul,
    Complex.ofReal_div,BareBound.denominator_cast]

end

end
end XuGap.MeasurableMaximum
#print axioms XuGap.MeasurableMaximum.tests
#print axioms XuGap.MeasurableMaximum.request
#print axioms XuGap.MeasurableMaximum.integrand
#print axioms XuGap.MeasurableMaximum.constant
#print axioms XuGap.MeasurableMaximum.to_unit
#print axioms XuGap.MeasurableMaximum.physical
#print axioms XuGap.MeasurableMaximum.restore
#print axioms XuGap.MeasurableMaximum.literal
#print axioms XuGap.MeasurableMaximum.integrable
#print axioms XuGap.MeasurableMaximum.variation
#print axioms XuGap.MeasurableMaximum.signed
#print axioms XuGap.MeasurableMaximum.compare
#print axioms XuGap.MeasurableMaximum.bound
#print axioms XuGap.MeasurableMaximum.attained
