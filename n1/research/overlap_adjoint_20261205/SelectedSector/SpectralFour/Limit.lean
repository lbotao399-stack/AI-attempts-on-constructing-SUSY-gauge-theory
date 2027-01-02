import SpectralFour.Windows

/-! A four-row observable bounds the low pair with one full power of threshold divided by spacing. The four-row quantity is an attained normalized value of the original ordered source. -/
namespace XuGap.SpectralFour
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
open ModeProduct (spectrum weight leading)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => fun i => weight (ModeProduct.spectrum (overlap U) i)
open WeylMaximum (least)
local notation "x" => WeylMaximum.least U
local notation "r" => weight (WeylMaximum.least U)
local notation "s" => Real.sqrt (WeylMaximum.least U)
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2
local notation "Y" => ModeProduct.density β U 4
open MeasureTheory
open NestedWindows (modes project)
open MeasurableMaximum (maxima)
variable (a : ℝ) (ha : 0 < a) (t : ℝ)
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "cost" => EvenEnvelope.value (n:=n) β 4 a Set.univ
local notation "moment" => WeylTail.moment (n:=n) β a t

include lo even hβ ha

theorem comparison (u : 0 ≤ t) :
    moment ≤ t / a * cost := by
  have checkA (A : Config n) : WeylTail.inverse β A t ≤ t * ModeProduct.density β A 4 := by
    rw [← same β A lo even hβ t,lowest β A lo even hβ t 2 (by decide) (by decide),
      two β A lo even hβ,mul_comm t]
    split
    · exact mul_le_mul_of_nonneg_left ‹_› (ModeProduct.nonnegative_density _ _ _)
    exact mul_nonneg (ModeProduct.nonnegative_density _ _ _) u
  have e := integral_mono (WeylTail.integrable β lo even t)
    ((ModeProduct.integrable β 4).const_mul t) checkA
  rw [integral_const_mul] at e
  rw [WeylTail.moment,EvenEnvelope.value,Measure.restrict_univ,show 4/2=(2:ℕ) by decide]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e ha.le)
    (BareBound.zero_mass β lo even).le).trans_eq ?_
  field_simp

theorem witness :
    ∃ F, MeasurableMaximum.tests a (fun _ _ => 1 : Config n → Fin 4 → Op n) F ∧
      ‖actualU1SourceFunctional _ (MeasurableMaximum.request β lo even a ha hβ F)‖ = cost := by
  obtain ⟨F,p,e⟩ := (MeasurableMaximum.actual β lo even a ha hβ _ _
    (MeasurableMaximum.all (n:=n) (k:=4) β lo even a ha hβ Set.univ (by decide))).1
  exact ⟨F,p,e.symm⟩

theorem transfer (u : 0 ≤ t) (F : Config n → Fin 2 → Slot n → ℂ)
    (p : MeasurableMaximum.tests a (WeylMaximum.project (fun _ => t)) F) :
    WeylMaximum.absolute β F a Set.univ ≤ t / a * cost :=
  (WeylTail.estimate β lo even a ha hβ t F p).2.trans
    ((WeylTail.difference β lo even a ha t).1.trans (comparison β lo even hβ a ha t u))

end

/-! Decay at every shrinking physical threshold follows from a uniform bound just at degree four for all normalized unprojected tests. -/
section
open ActualFiniteSU2OverlapU01 MeasureTheory Filter Topology
variable (q : ActualU1FiniteStages) (t : ℕ → ℝ)
    (u : ∀ i, 0 ≤ t i)
    (w : Tendsto (fun i => t i / (q i).spacing) atTop (𝓝 0))
include u w

theorem shrink (C : ℝ) (p : ∀ i, EvenEnvelope.value (n:=(q i).geometry.n)
    (q i).beta 4 (q i).spacing Set.univ ≤ C) : WeylTail.resolved q t := by
  apply WeylTail.tests
  have a := w.mul_const C
  rw [zero_mul] at a
  refine squeeze_zero (fun i => WeylTail.positive (q i).beta (q i).geometry.lower
    (q i).geometry.even (q i).spacing (q i).spacing_pos (t i)) (fun i => ?_) a
  exact (WeylTail.difference (q i).beta (q i).geometry.lower (q i).geometry.even
    (q i).spacing (q i).spacing_pos (t i)).1.trans
    ((comparison (q i).beta (q i).geometry.lower (q i).geometry.even (q i).beta_nonneg
      (q i).spacing (q i).spacing_pos (t i) (u i)).trans
       (mul_le_mul_of_nonneg_left (p i) (div_nonneg (u i) (q i).spacing_pos.le)))

theorem four_tests (C : ℝ)
    (p : ∀ i, ∀ F : (q i).gaugeConfig → Fin 4 → (q i).slots → ℂ,
      MeasurableMaximum.tests (q i).spacing (fun _ _ => 1) F →
      ‖actualU1SourceFunctional _ (MeasurableMaximum.request (q i).beta
        (q i).geometry.lower (q i).geometry.even (q i).spacing
        (q i).spacing_pos (q i).beta_nonneg F)‖ ≤ C) :
    WeylTail.resolved q t ∧ WeylTail.signed q t := by
  have h : WeylTail.resolved q t := by
    apply shrink q t u w C
    intro i
    obtain ⟨F,b,e⟩ := witness (q i).beta (q i).geometry.lower (q i).geometry.even
      (q i).beta_nonneg (q i).spacing (q i).spacing_pos
    exact e.symm.trans_le (p i F b)
  exact ⟨h,WeylTail.implication q t h⟩

end

end
end XuGap.SpectralFour
#print axioms XuGap.SpectralFour.comparison
#print axioms XuGap.SpectralFour.witness
#print axioms XuGap.SpectralFour.transfer
#print axioms XuGap.SpectralFour.shrink
#print axioms XuGap.SpectralFour.four_tests
