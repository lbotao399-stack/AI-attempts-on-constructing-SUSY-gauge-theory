import XuGap.MagneticErrors
import XuGap.MagneticIntegral
import XuGap.MagneticSign

/-!
# Uniform positive lower bound after the terminal gauge integration

The frame, common factor and error can all depend on the terminal
links. Only their lower or upper bounds are fixed across cutoffs.
-/
noncomputable section
open Finset
namespace XuGap
variable {I X : Type} [Fintype I] [Fintype X]
open scoped InnerProductSpace
open ContinuousLinearMap
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : OrthonormalBasis X ℂ H) (v : OrthonormalBasis (Fin 4) ℂ K) (T : K →L[ℂ] H)
open MeasureTheory Filter
variable [DecidableEq I] {f : I → X → ℝ} {bad : I → Finset I}
  {B : I → Finset X} {σ₀ c : ℝ}

structure TerminalReading (e : OrthonormalBasis X ℂ H) (v : OrthonormalBasis (Fin 4) ℂ K)
    (f : I → X → ℝ) (bad : I → Finset I) (B : I → Finset X) (σ₀ c : ℝ) where
  frame : K →L[ℂ] H
  contract : ∀ z, ‖frame z‖ ≤ ‖z‖
  columns : ∀ j, 15/16 ≤ ‖frame (v j)‖
  ρ : ℝ
  row : ∀ x, magneticWeight e frame x ≤ ρ
  count : ∀ i, ((B i).card : ℝ)*ρ ≤ 1/4
  scalar : ℝ
  floor : σ₀ ≤ scalar
  terms : I → I → ℝ
  value : c = scalar * outsidePairs bad terms
  ε : ℝ
  approx : ∀ i j, j ∉ bad i →
    pairMinor (boxWeight f (magneticWeight e frame))
      (boxOverlap f (magneticGramOverlap e frame)) i j - terms i j ≤ ε
  budget : pairCount bad * ε ≤ 1/8

variable {e v} (h : TestPartition f) (k : CoversDiscarded bad B f)
    (u : 0 < σ₀)
include h k u

theorem TerminalReading.lower (d : TerminalReading e v f bad B σ₀ c) :
    σ₀*(3/4) ≤ c := by
  have a := terminal_pair_sum e v d.frame d.contract d.columns h k d.row d.count d.approx d.budget
  rw [d.value]
  exact mul_le_mul d.floor a (by norm_num) (u.le.trans d.floor)

variable {G β : Type} [MeasurableSpace G] {μ : Measure G}
    {p : Filter β} {A : Set G} {P : β → ℂ} {Z : ℝ}

theorem magnetic_margins (ha : MeasurableSet A) (hm : 0 < μ.real A) (hz : 0 < Z)
    (d : ∀ᶠ n in p, ∃ F : G → ℝ, ∃ t : ℝ, Integrable F μ ∧
      (∀ᵐ z ∂μ, 0 ≤ F z) ∧ (∀ z ∈ A, Nonempty (TerminalReading e v f bad B σ₀ (F z))) ∧
      0 < t ∧ t ≤ Z ∧ P n = (↑((∫ z, F z ∂μ) / t) : ℂ)) :
    MagneticIntegralPatch p μ A (σ₀*(3/4)) Z P := by
  refine ⟨ha,hm,by positivity,hz,?_⟩
  filter_upwards [d] with n hn
  obtain ⟨F,t,hF,a,b,s,r,y⟩ := hn
  exact ⟨F,t,hF,a,fun z hz => (Classical.choice (b z hz)).lower h k u,s,r,y⟩

#print axioms XuGap.TerminalReading.lower
#print axioms XuGap.magnetic_margins
end XuGap
