import WeylMaximum.Negative

/-! Normalize the conjugate odd response as the first row. Both rows stay at the least height and give the nonnegative real optimum. -/
namespace XuGap.WeylMaximum
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew ActualU2GWAlgebra ActualU2GaugeMass
open MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open TwoCofactor (ratio opposite)
open SpectralWindows (splitAt)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (t : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "Γ" => chir (n:=n)
local notation "W" => fieldWord U masslessTuning 2
local notation "G" => gaugeDensity β U
local notation "B" => TwoCofactor.opposite U
local notation "P" => PairedCells.cell U (SpectralWindows.splitAt t) true
variable (b : Fin 2 → ℝ)
local notation "t₀" => min (b 0) (b 1)
local notation "Y" => Fin 2 → Slot n → ℂ
local notation "x" => least U
local notation "r" => Real.sqrt (TwoCofactor.ratio (least U))
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2

include z

theorem equality (a : 0 < r) :
    ∃ F : Y, (∀ i, length (F i) = 1) ∧ (∀ i, lowest U (F i)) ∧
      F 0 ᵥ* Γ = F 0 ∧ F 1 ᵥ* Γ = -F 1 ∧
      F 0 ⬝ᵥ (F 1 ᵥ* B) = (r:ℂ) := by
  obtain ⟨w,y,h,u⟩ := unit_negative β U z a
  have p : length (w ᵥ* B) = r := by rw [response β U z w h,y,mul_one]
  let q := (r:ℂ)⁻¹ • star (w ᵥ* B)
  have e : q ᵥ* Γ = q := by
    have t := flip β U z w (-1) (by simpa using u)
    unfold q
    rw [smul_vecMul,t]
    simp
  have v0 : q ⬝ᵥ (w ᵥ* B) = (r:ℂ) := by
    unfold q
    rw [smul_dotProduct,dotProduct_comm,square,p,smul_eq_mul,
      Complex.ofReal_pow,pow_two,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr a.ne'),
      one_mul]
  refine ⟨![q,w],?_,?_,e,u,v0⟩
  · intro i
    fin_cases i
    · change length q = 1
      unfold q
      rw [scale _ _ a,OrderedBound.star_length,p,inv_mul_cancel₀ a.ne']
    exact y
  intro i
  fin_cases i
  · exact normalized U _ _ (star_eigen β U z w h)
  exact h

omit z in
include lo even in
theorem point :
    ∃ F : Y, (∀ i, length (F i) ≤ 1) ∧ (∀ i, F i ᵥ* project b U i = F i) ∧
      (G : ℂ) * W F = (density β U b : ℂ) := by
  by_cases a : density β U b = 0
  · exact ⟨fun _ => 0,fun _ => MeasurableMaximum.length_zero.trans_le zero_le_one,
      fun _ => zero_vecMul _,by rw [MeasurableMaximum.empty U (by decide : 0 < 2),
      mul_zero,a,Complex.ofReal_zero]⟩
  have t : Real.sqrt x ≤ t₀ := by
    by_contra e
    exact a (if_neg e)
  rw [density,if_pos t] at a ⊢
  have g0 : G ≠ 0 := by
    intro e
    exact a (by rw [ModeProduct.density,e,zero_mul,zero_mul])
  obtain ⟨F,u,h,p,q,w⟩ := equality β U g0
    ((Real.sqrt_nonneg _).lt_of_ne (Ne.symm (right_ne_zero_of_mul a)))
  refine ⟨F,fun i => (u i).le,(fixed U b F).mpr ⟨?_,p,q⟩,?_⟩
  · intro i
    apply occupied U (b i) (F i) (h i)
    fin_cases i
    · exact t.trans (min_le_left _ _)
    exact t.trans (min_le_right _ _)
  have y := value β U g0 lo even (F 0) (F 1) p q
  rwa [show ![F 0,F 1] = F by funext i; fin_cases i <;> rfl,w,← Complex.ofReal_mul] at y

end

/-! The opposite-chirality maximum is attained on every link event with the original spacing and massless denominator. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew ActualU2GWAlgebra ActualU2GaugeMass
open MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open TwoCofactor (ratio opposite)
open SpectralWindows (splitAt)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (t : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "Γ" => chir (n:=n)
local notation "W" => fieldWord U masslessTuning 2
local notation "G" => gaugeDensity β U
local notation "B" => TwoCofactor.opposite U
local notation "P" => PairedCells.cell U (SpectralWindows.splitAt t) true
variable (b : Fin 2 → ℝ)
local notation "t₀" => min (b 0) (b 1)
local notation "Y" => Fin 2 → Slot n → ℂ
local notation "x" => least U
local notation "r" => Real.sqrt (TwoCofactor.ratio (least U))
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2

include lo even

theorem dominated : density β U b ≤ M := by
  obtain ⟨F,p,_,e⟩ := point β U lo even b
  have y := MeasurableMaximum.upper β U F p
  rwa [e,Complex.norm_of_nonneg (nonnegative β U b)] at y

theorem integrable :
    Integrable (fun A : Config n => density β A b) (linkMeasure n) := by
  refine (ModeProduct.integrable β 2).mono' (borel β b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun A => ?_)
  rw [Real.norm_of_nonneg (nonnegative β A b)]
  exact dominated β A lo even b

theorem realize :
    ∃ F : Config n → Y, (∀ i, BareBound.BoundedRow (fun A => F A i)) ∧
      ∀ A, (∀ i, length (F A i) ≤ 1) ∧ (∀ i, F A i ᵥ* project b A i = F A i) ∧
        (gaugeDensity β A : ℂ) * fieldWord A masslessTuning 2 (F A) =
          (density β A b : ℂ) :=
  MeasurableMaximum.realize β (project b) (entries b) _
    (Complex.continuous_ofReal.measurable.comp (borel β b)) (fun A => point β A lo even b)

variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β) (E : Set (Config n))
include ha hβ

theorem maximum :
    MeasurableMaximum.maxima β a (project b) E
      (a * (∫ A in E, density β A b ∂linkMeasure n) /
        Complex.re (denominator (n:=n) β masslessTuning)) := by
  have y := MeasurableMaximum.greatest β lo even a ha hβ (project b) _
    (fun A => upper β A lo even b) (realize β lo even b)
    (fun A => nonnegative β A b) (integrable β lo even b) E
  rw [MeasurableMaximum.power a ha (by decide : Even 2),show 2/2=1 by decide,pow_one] at y
  exact y

end

end
end XuGap.WeylMaximum
#print axioms XuGap.WeylMaximum.equality
#print axioms XuGap.WeylMaximum.point
#print axioms XuGap.WeylMaximum.dominated
#print axioms XuGap.WeylMaximum.integrable
#print axioms XuGap.WeylMaximum.realize
#print axioms XuGap.WeylMaximum.maximum
