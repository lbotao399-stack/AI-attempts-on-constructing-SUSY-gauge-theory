import BoundaryWords.SampleBound

/-! The scalar subtraction uses its own finite collection of derivative orders. Its polynomial growth is stated independently of the dimension condition on R. -/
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
open LatticeDag.Symmetry LatticeDag.OneMap
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {tr : Trajectory} {k r d : ℕ} {R : Renormalization tr}
variable {V : Label} {n : ℕ} [NeZero n] {a m : ℝ}
variable {f g : ℕ → ℝ} {i N : ℕ}
variable {M : ℕ → ℝ}
open LatticeDag.BoundsSplit PairedWords
variable {D : Notes tr} {z : Constants}
open GoT
variable {τ : ℝ} {T : Finset (List (Fin 4))} {μ : Fin 4} {w : Word}

def scalarCap (T : Finset (List (Fin 4))) (z : Constants) (i : ℕ) (V : Label) (N : ℕ) :=
  ∑ γ ∈ T, ‖z i N V γ‖

def ScalarPowers (tr : Trajectory) (z : Constants) (i : ℕ) : Prop :=
  ∀ V, ∃ T : Finset (List (Fin 4)), (∀ᶠ N in atTop, (z i N V).support ⊆ T) ∧
    ∀ γ ∈ T, Grows tr (fun N => ‖z i N V γ‖)

theorem scalar_growth (q : ScalarPowers tr z i) (V : Label) :
    ∃ T, (∀ᶠ N in atTop, (z i N V).support ⊆ T) ∧ Grows tr (scalarCap T z i V) := by
  obtain ⟨s,hs,g⟩ := q V
  exact ⟨s,hs,growth_sum s (fun γ N => ‖z i N V γ‖) g⟩

theorem bound_scalar {φ : Test} (e : (z i N V).support ⊆ T) (s : Sample tr i N T φ τ) :
    ‖averagedNumber tr i N (z i N V) φ‖ ≤ tr.side i ^ 4 * (τ * scalarCap T z i V N) := by
  apply (norm_sum_le _ _).trans
  apply bound_site_sum
  intro x
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (tr.a_pos _).le,
    Finsupp.sum_of_support_subset _ e _ (by simp)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  rw [scalarCap,Finset.mul_sum]
  refine Finset.sum_le_sum fun γ h => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (s γ h x) (norm_nonneg _)

theorem bound_smear (R : Renormalization tr) (g : V ∈ Label.dim r)
    (p : 0 < M N) (b : M N ≤ 1) (U : Config (tr.size i N)) {φ : Test}
    (s : Sample tr i N (derivatives r) φ τ) (t : 0 ≤ τ) :
    weighted (M N) (order (R.smear i N V φ U)) ≤ tr.side i ^ 4 * (τ * fieldCap R i V r M N) := by
  rw [Renormalization.smear,map_sum]
  exact (weighted_sum _ _ _).trans (bound_site_sum tr i N _ (bound_sample R g p b U s t))

#print axioms BoundaryWords.scalarCap
#print axioms BoundaryWords.ScalarPowers
#print axioms BoundaryWords.scalar_growth
#print axioms BoundaryWords.bound_scalar
#print axioms BoundaryWords.bound_smear

end BoundaryWords
end
