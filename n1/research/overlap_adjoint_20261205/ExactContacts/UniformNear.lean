import ExactContacts.FullExpense

/-!
# The partition is regular in an exponential ball of arbitrary matrix perturbations
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}
open XuGap.OriginalMeasure LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {g : Geometry} {β C r t : ℝ}

theorem uniform_near :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Geometry) (β : ℝ), 0 ≤ β → β ≤ (g.n:ℝ)^2 →
    ∀ r : ℝ, 0 ≤ r → C^(g.n^4)*r ≤ 1 →
    ∀ S : Config g.n → Op g.n, SeaDisk.Near β S r → Probeable β S →
      ‖denominator (n:=g.n) β 0‖/2 ≤ ‖SeaDisk.partition β S‖ ∧
      ∀ P ∈ LatticeDag.Compact.Good g.n, ∀ B : ℝ, 0 ≤ B →
        (∀ U, weighted 1 (P U) ≤ B) → SummableLinks β (SeaDisk.inserted S P) →
        ‖readPerturbed β S P - expect β 0 P‖ ≤ C^(g.n^4)*r*B := by
  obtain ⟨C,p,h⟩ := perturbation_cost
  refine ⟨C,p,fun g β a b r k w S e u => ?_⟩
  have v := h g β a b r k w
  have f := relative_half a k (v.trans w) e u
  refine ⟨floor_of_small f,fun P q B j t y => ?_⟩
  have d : 0 ≤ SeaDisk.loss (drift g.n 1 r) :=
    mul_nonneg (Real.exp_nonneg _) (drift_nn _ zero_lt_one k)
  exact (double_cost g.even q j t e u y (vacuum_nz g a) f).trans
    ((quadratic_charge (expense_lower g a) j d).trans (mul_le_mul_of_nonneg_right v j))

theorem exponential_disk :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (g : Geometry) (β : ℝ), 0 ≤ β → β ≤ (g.n:ℝ)^2 →
      Free (sea g.n β) (c^(g.n^4)) := by
  obtain ⟨C,p,h⟩ := uniform_near
  have d := zero_lt_one.trans_le p
  refine ⟨C⁻¹,by positivity,inv_le_one_of_one_le₀ p,fun g β a b z u => ?_⟩
  have m : C^(g.n^4)*C⁻¹^(g.n^4) ≤ 1 := by
    rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ d.ne')]
  rw [← partition_mass]
  exact norm_pos_iff.mp ((half_pos (norm_pos_iff.mpr (vacuum_nz g a))).trans_le
    (h g β a b _ (by positivity) m _ (mass_near _ _ u) (probeable_mass _ _ _)).1)

end ExactContacts.Volume
