import TargetThinOrders.Cardinality

/-! Only a fixed finite number of scalar readings is needed at any requested order. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability
open TargetThinVolume (vacuum)
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinPressure
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
open TargetThinPolynomials
variable {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m : ℕ}
def scalar (c : SU2 → ℝ) (K : ℕ → ℕ → ℕ+) (β' : ℕ → ℕ → ℝ) (m j : ℕ) : Prop :=
  slow (fun n => (K m n : ℝ))
    (fun n => (nativePoly (K m n) (β' m n) c true).coeff j)

theorem slow_head (hc : IsCutoff c)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (h : ∀ j ≤ k+1, scalar c K β' m j) :
    slow (fun n => (K m n : ℝ))
      (fun n => Head (row (nativePoly (K m n) (β' m n) c true)) k) := by
  let f (j n : ℕ) :=
    if j ≤ k+1 then ‖(nativePoly (K m n) (β' m n) c true).coeff j‖ else (0:ℝ)
  have sf : ∀ j, slow (fun n => (K m n : ℝ)) (f j) := by
    intro j
    by_cases hj : j ≤ k+1
    · simpa only [f,if_pos hj] using slow.norm (h j hj)
    · simpa only [f,if_neg hj] using slow.const hk (0:ℝ)
  have he (n : ℕ) : Head (row (nativePoly (K m n) (β' m n) c true)) k =
      ∑ j ∈ range (k+2), f j n := by
    refine sum_congr rfl fun j hj => ?_
    dsimp only [f]
    rw [coeval _ (polynomial_nonneg _ _ hc),if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
  simp_rw [he]
  exact slow.sum hk _ f sf

theorem from_orders (hc : IsCutoff c)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) {q : ℕ}
    (h : ∀ j ≤ q/2+1, scalar c K β' m j) :
    centerAt c K β' m q := by
  refine ⟨fun n => bound (K m n) (β' m n) c q,?_,?_⟩
  · exact (slow.const hk ((2:ℝ)^(q/2))).mul
      ((slow.const hk (budget (q/2))).mul (slow_head hc hk h))
  · exact Eventually.of_forall fun n =>
      ⟨bound_nn _ _ hc _,fun w hw => centered_order (β' m n) hc w hw⟩

end
end TargetThinOrders

#print axioms TargetThinOrders.scalar
#print axioms TargetThinOrders.slow_head
#print axioms TargetThinOrders.from_orders
