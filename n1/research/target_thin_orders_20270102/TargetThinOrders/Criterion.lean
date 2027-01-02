import TargetThinOrders.Forward

/-! The two implications use the original array with its actual vacuum at every order. -/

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
theorem from_centered (hc : IsCutoff c)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) {j : ℕ}
    (h : centerAt c K β' m (2*j)) : scalar c K β' m j := by
  obtain ⟨B,hB,hf⟩ := h
  let z := fun n => (K m n : ℝ)
  have sz : slow z z := by
    simpa only [Real.rpow_one] using slow.real_pow hk 1
  have p := (((slow.const hk (6:ℝ)).mul (sz.pow hk 4)).pow hk j).mul hB
  intro ε he
  filter_upwards [p ε he,hf] with n hn r
  refine (reverse_order (β' m n) hc r.2).trans ?_
  have k : ((((6 * (K m n).val^4).choose j : ℕ) : ℝ)) ≤
      (6 * z n ^ 4)^j := by
    have hc' := (Nat.cast_le (α := ℝ)).mpr (Nat.choose_le_pow (6 * (K m n).val^4) j)
    simpa only [z, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hc'
  exact (mul_le_mul_of_nonneg_right k r.1).trans ((le_abs_self _).trans hn)

theorem centered_iff (hc : IsCutoff c)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) :
    (∀ q, centerAt c K β' m q) ↔ ∀ j, scalar c K β' m j :=
  ⟨fun h j => from_centered hc hk (h (2*j)),
    fun h _ => from_orders hc hk fun j _ => h j⟩

theorem scalar_of_witness (hc : IsCutoff c)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (h : witness hc K β' m) : ∀ j, scalar c K β' m j :=
  (centered_iff hc hk).mp (centered_of_witness hk h)

end
end TargetThinOrders

#print axioms TargetThinOrders.from_centered
#print axioms TargetThinOrders.centered_iff
#print axioms TargetThinOrders.scalar_of_witness
