import Su2Quartic.Decay

/-! An exact contraction for weighted coefficient arrays under the physical conditional probability. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open XuGap.Su2Construction.Network
variable [NeZero n] {β m M : ℝ} {V : Config n} {d : Window}

/-- A weighted sum over a complete finite family passes through the normalized
law with constant one. The bound does not depend on a lower floor for the partition. -/
theorem expect_sum {I : Type} [Fintype I] (e : Even n) (hm : 0 ≤ m)
    (V : Config n) (f : I → Config (n*3) → ℂ) (hf : ∀ i, Block.Bounded (n*3) (f i))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ U, (∑ i, ‖f i U‖ * w i) ≤ C) :
    ∑ i, ‖expectation β m V (f i)‖ * w i ≤ C := by
  rcases (partition_nonneg e hm β V).eq_or_lt with hz|hp
  · simpa [expectation,← hz] using hc
  let F (i : I) := fun x => (density β m (rebuild V x):ℂ) * f i (rebuild V x)
  have hi (i : I) : Integrable (F i) (fiberHaar n) :=
    ((density_bounded n β m).mul (hf i)).slice V
  have hg (i : I) : Integrable (fun x => ‖F i x‖ * w i) (fiberHaar n) :=
    (hi i).norm.mul_const _
  have hh (i : I) :
      ‖expectation β m V (f i)‖ * w i ≤
        (∫ x, ‖F i x‖ * w i ∂fiberHaar n) / partition β m V := by
    rw [expectation,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_mul_eq_mul_div,
      integral_mul_const]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (norm_integral_le_integral_norm (F i)) (hw i)) hp.le
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)).trans
  rw [← Finset.sum_div,div_le_iff₀ hp,mul_comm C,← integral_finset_sum _
    (fun i _ => hg i),partition,integrateFiber,← integral_mul_const]
  apply integral_mono (integrable_finset_sum _ (fun i _ => hg i))
    ((fiber_integrable (density_continuous n β m) V).mul_const _)
  intro x
  simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg e hm β _),
    mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h _) (density_nonneg e hm β _)

theorem quadratic_row (e : Even n) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (β : ℝ) (V : Config n) (i : Slot n) :
    (∑ j, ‖quadratic β m V i j‖ * Real.exp (d.rate * distance i j)) ≤ reducedCost d.rate :=
  expect_sum (β:=β) e hm V _ (entry_bounded β hm i) _ (fun _ => (Real.exp_pos _).le)
    (reduced_nonneg d.rate_pos) (fun U => reduced_row hm hM hd β U i)

end XuGap.Su2Construction.Quartic
end
