import XuGap.FilledLattice
import XuGap.FilledIntegral

/-!
# All-cell bound for the undivided numerator, given the marked expansion

Here u is the sole unmarked scalar removed at the fixed observation
level. There is no partition-function estimate or assumption of
independence under physical links in this implication.
-/

noncomputable section
open LatticeGap GoT MeasureTheory
namespace XuGap.Filled

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
    {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (c : Fin k → ℂ)
    {S : Scale} {B : Data} (P : Plan S B)
    (cells : ℕ) (u : ℝ)

/-- The statement needed of the exact block integration. Terminal
arguments have only the original reference probability law. -/
def Representation : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (F : Ω → ℂ),
    IsProbabilityMeasure μ ∧ Integrable F μ ∧
    (Real.exp (-u) : ℂ) * numerator R i N V f c = (∫ w, F w ∂μ) ∧
    ∀ᵐ w ∂μ, Reading P k cells N 1 (F w)

theorem scaled (ht : B.t ≤ N) (hk : k ≤ B.k * cells)
    (h : Representation R i N V f c P cells u) :
    Real.exp (-u) * ‖numerator R i N V f c‖ ≤ P.base ^ cells := by
  obtain ⟨Ω,m,μ,F,hμ,_,he,hf⟩ := h
  haveI : IsProbabilityMeasure μ := hμ
  have hx := integrate_one ht hk hf
  rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hx
  exact hx

theorem undivided (ht : B.t ≤ N) (hk : k ≤ B.k * cells)
    (h : Representation R i N V f c P cells u) :
    ‖numerator R i N V f c‖ ≤ Real.exp u * P.base ^ cells := by
  have hx := scaled R i N V f c P cells u ht hk h
  rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hx

#print axioms XuGap.Filled.Representation
#print axioms XuGap.Filled.scaled
#print axioms XuGap.Filled.undivided

end XuGap.Filled
