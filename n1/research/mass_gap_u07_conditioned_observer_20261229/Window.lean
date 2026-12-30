import PairObserver.LowView

/-! A sharp native window, with regularized reading fixed before every occupation. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
variable [Fintype L] {s u V : ℝ}
variable {γ μ : Type} [Fintype γ] [DecidableEq γ] [Fintype μ]
  {W : Matrix γ (Slot n) ℂ} {Z : Matrix (Slot n) γ ℂ}
  {w : Finset L → μ → ℝ} {L₀ M₀ u' V' z : ℝ}
open Finset

def edge (U : Config n) (u : ℝ) := diagonal (native U) (band U u)

theorem edge_proj (U : Config n) (u : ℝ) : edge U u * edge U u = edge U u := by
  change edge U u * (∑ i, ((band U u i:ℝ):ℂ) • (native U).P i) =
      ∑ i, ((band U u i:ℝ):ℂ) • (native U).P i
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,edge,diagonal_right]
  unfold band
  split <;> simp

theorem edge_low (U : Config n) (u : ℝ) : ‖1-edge U u‖ ≤ 1 := by
  rw [edge,← complement]
  apply diagonal_norm_le
  · intro i
    unfold band
    split <;> simp
  · intro i
    unfold band
    split <;> simp

def nativeRead (U : Config n) (W : Matrix γ (Slot n) ℂ) (u a : ℝ) :=
  reconstruct (edge U u) W a

def rest (U : Config n) (W : Matrix γ (Slot n) ℂ) (u a : ℝ) :=
  residual (edge U u) (nativeRead U W u a) W

theorem window (U : Config n) (W : Matrix γ (Slot n) ℂ) (u a : ℝ) (ha : 0 ≤ a) :
    ‖nativeRead U W u a‖ ≤ a/2 ∧ ‖rest U W u a‖ ≤ 1 ∧
    (rest U W u a)ᴴ = rest U W u a ∧ edge U u * rest U W u a = 0 ∧
    rest U W u a * edge U u = 0 ∧ a*‖W * rest U W u a‖ ≤ 1/2 := by
  have t := edge_proj U u
  have e : (edge U u)ᴴ = edge U u := diagonal_real _ _
  exact ⟨ridge_bound _ _ _ ha,ridge_view _ _ _ t (edge_low U u),ridge_real _ _ _ e,
    ridge_left _ _ _ t e,ridge_right _ _ _ t,residual_gain _ _ _ t e ha⟩

#print axioms PairObserver.edge
#print axioms PairObserver.edge_proj
#print axioms PairObserver.edge_low
#print axioms PairObserver.nativeRead
#print axioms PairObserver.rest
#print axioms PairObserver.window

end PairObserver
end
