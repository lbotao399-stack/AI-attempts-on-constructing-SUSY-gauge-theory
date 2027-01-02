import MeasurableMaximum.Path

/-! A projected pointwise maximizer gives the exact maximum of the original normalized source functional and of the normalized absolute integral. -/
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

def maxima (y : ℝ) :=
  IsGreatest {t : ℝ | ∃ R, tests a P R ∧ t = variation β a R E} y ∧
  IsGreatest {t : ℝ | ∃ R, tests a P R ∧ t = ‖signed β a R E‖} y ∧
  ∃ R, tests a P R ∧ variation β a R E = y ∧ signed β a R E = (y : ℂ)

include lo even ha hβ m s b iw

theorem greatest : maxima β a P E M := by
  obtain ⟨R,u,p⟩ := attained β a ha P w s b
  have e := p E
  have h : 0 ≤ M := div_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
    (integral_nonneg b)) (BareBound.zero_mass β lo even).le
  refine ⟨⟨⟨R,u,e.1.symm⟩,?_⟩,⟨⟨R,u,?_⟩,?_⟩,R,u,e⟩
  · rintro y ⟨T,v,rfl⟩
    exact bound β lo even a ha hβ P T w m iw E v
  · rw [e.2,Complex.norm_of_nonneg h]
  rintro y ⟨T,v,rfl⟩
  exact (compare β lo even E (integrand β a T)).trans (bound β lo even a ha hβ P T w m iw E v)

omit m s b iw in
theorem actual (y : ℝ) (h : maxima β a P Set.univ y) :
    IsGreatest {t : ℝ | ∃ R, tests a P R ∧ t =
      ‖actualU1SourceFunctional _ (request β lo even a ha hβ R)‖} y := by
  simpa only [literal,signed,Measure.restrict_univ] using h.2.1

omit m s b iw in
theorem exact (y : ℝ) (h : maxima β a P Set.univ y) :
    ∃ R, tests a P R ∧ actualU1SourceFunctional _ (request β lo even a ha hβ R) = (y : ℂ) := by
  obtain ⟨R,u,_,t⟩ := h.2.2
  exact ⟨R,u,by simpa only [literal,signed,Measure.restrict_univ] using t⟩

end

/-! For even degree the bound by the integrated leading product is attained. This holds at each spacing and on every link event. -/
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

variable (E : Set (Config n)) (hk : Even k)

include ha in
theorem power (h : Even k) : (Real.sqrt a)^k = a^(k/2) := by
  have t : k = 2*(k/2) := by obtain ⟨j,rfl⟩ := h; omega
  conv => lhs; rw [t,pow_mul,Real.sq_sqrt ha.le]

include lo even ha hβ hk

theorem all :
    maxima β a (fun _ _ => 1 : Config n → Fin k → Op n) E
      (a^(k/2) * (∫ A in E, ModeProduct.density β A k ∂law) / Z) := by
  rw [← power a ha hk]
  refine greatest β lo even a ha hβ _ (fun A => ModeProduct.density β A k)
    (fun A R b _ => upper β A R b) ?_ (fun A => ModeProduct.nonnegative_density β A k)
    (ModeProduct.integrable β k) E
  obtain ⟨T,b,t⟩ := full β lo even hk
  exact ⟨T,b,fun A => ⟨(t A).1,fun _ => vecMul_one _,(t A).2⟩⟩

end

end
end XuGap.MeasurableMaximum
#print axioms XuGap.MeasurableMaximum.maxima
#print axioms XuGap.MeasurableMaximum.greatest
#print axioms XuGap.MeasurableMaximum.actual
#print axioms XuGap.MeasurableMaximum.exact
#print axioms XuGap.MeasurableMaximum.power
#print axioms XuGap.MeasurableMaximum.all
