import BoundaryWords.RealChange
import BoundaryWords.Transfer

/-! It suffices to bound the real response from above. Its magnitude need not go to zero. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r : ℝ}

theorem upper_real {R : Fin k → Fin k → ℂ} {c : Fin k → ℂ}
    (e : (quadratic c R).im = 0) (hr : 0 ≤ r) (t : (quadratic c R).re ≤ r) :
    upperTest R c r := by
  set z := quadratic c R
  have h : z = (z.re:ℂ) := Complex.ext rfl e
  by_cases b : z.re ≤ 0
  · refine ⟨-z.re,neg_nonneg.mpr b,?_⟩
    change ‖z + _‖ ≤ _
    rwa [Complex.ofReal_neg,← h,add_neg_cancel,norm_zero]
  · refine ⟨0,le_rfl,?_⟩
    change ‖z + _‖ ≤ _
    rw [Complex.ofReal_zero,add_zero,h,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (lt_of_not_ge b)]
    exact t

def ResponseAbove (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) :=
  ∀ c : Fin k → ℂ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᶠ N in atTop,
    ∃ (u : ℝ) (d : ℕ), 0 ≤ u ∧ covers D i N μ W r u d ∧
      (quadratic c (changes D i N μ W u d)).re ≤ r

theorem ResponseAbove.test (h : ResponseAbove D i μ W) (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) : FaceTest D i μ W := by
  intro c r hr h1
  filter_upwards [h c r hr h1,changes_real p hd hw] with N e g
  obtain ⟨u,d,hu,v,b⟩ := e
  exact ⟨u,d,hu,v,upper_real (g u hu d c) hr.le b⟩

#print axioms BoundaryWords.upper_real
#print axioms BoundaryWords.ResponseAbove
#print axioms BoundaryWords.ResponseAbove.test

end BoundaryWords
end
