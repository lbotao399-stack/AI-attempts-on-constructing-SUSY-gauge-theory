import PairedWords.Compensation
import PairedWords.Comparison

/-! The two independent errors are taken at their own scales. The unmarked comparison need not be close at the starting resolution. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
open TwistedVacuum
variable {W : Fin k → Word} {M ε c : ℝ} {t N : ℕ}

structure Retained (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word)
    (t : ℕ) (M tail : ℝ) where
  kept : Matrix (Fin k) (Fin k) ℂ
  P : Plane tr i N μ k
  c : ℝ
  positive : 0 < c
  vacuum : 1 ≤ M * (c * ‖denominatorA tr i N‖)
  start : ∀ x y, ‖rawMatrix D i N μ W x y - kept x y‖ ≤ tail * ‖denominatorA tr i N‖
  history : Recorded (compensate c kept) (compensate c P.raw) M (allowance t N)

variable {tail : ℝ} (a : Retained D i N μ W t M tail)

theorem Retained.diagonal (hM : 0 ≤ M) (x : Fin k) :
    ‖a.P.raw x x‖ ≤ majorant M * ‖denominatorA tr i N‖ := by
  refine (a.history.auxiliary a.positive a.vacuum x x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold majorant
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) (by linarith)) hM

theorem Retained.entry (hM : 0 ≤ M) (x y : Fin k) :
    ‖rawMatrix D i N μ W x y - a.P.raw x y‖ ≤
      (tail + majorant M * allowance t N) * ‖denominatorA tr i N‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (a.kept x y) _).trans
  rw [add_mul]
  have he : 0 ≤ allowance t N := by unfold allowance; positivity
  exact add_le_add (a.start x y) (a.history.error hM he a.positive a.vacuum x y)

def TwoScales (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ N in atTop, Nonempty (Retained D i N μ W t M (τ t))

theorem TwoScales.compare (h : TwoScales D i μ W) : Comparison D i μ W := by
  obtain ⟨τ,hτ,ht⟩ := h
  refine ⟨τ,hτ,?_⟩
  filter_upwards [ht] with t hs
  obtain ⟨b,hb,h⟩ := hs
  refine ⟨majorant b,?_⟩
  filter_upwards [h] with N hN
  obtain ⟨a⟩ := hN
  exact ⟨a.P,a.diagonal hb,a.entry hb⟩

#print axioms PairedWords.Retained
#print axioms PairedWords.Retained.diagonal
#print axioms PairedWords.Retained.entry
#print axioms PairedWords.TwoScales
#print axioms PairedWords.TwoScales.compare

end PairedWords
end
