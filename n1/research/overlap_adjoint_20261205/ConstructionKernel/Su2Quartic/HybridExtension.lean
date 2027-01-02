import Su2Quartic.Extension

/-! Continuous extension to the whole Haar product with the same exponential spatial cost. -/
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
open XuGap.Su2Construction.Weighted
variable {β m M t : ℝ} {d : Window}

variable [NeZero n] {V : Config n}

def displacement (s m : ℝ) (i j : Slot n) (w w' : Block.Fiber n) :=
  fiberCost s m * Real.exp (-s * distance i j) * ∑ e, chord s i w w' e

theorem fiberCost_nonneg (s m : ℝ) : 0 ≤ fiberCost s m :=
  mul_nonneg (schurCost_nonneg _ _) (by positivity)

omit [NeZero n] in
theorem displacement_diag (s m : ℝ) (i j : Slot n) (w : Block.Fiber n) :
    displacement s m i j w w = 0 := by
  simp [displacement,chord]

omit [NeZero n] in
theorem displacement_symm (s m : ℝ) (i j : Slot n) (w v : Block.Fiber n) :
    displacement s m i j w v = displacement s m i j v w := by
  unfold displacement chord
  simp only [norm_sub_rev (adMatrix (w _)) (adMatrix (v _))]

omit [NeZero n] in
theorem displacement_triangle (s m : ℝ) (i j : Slot n) (w v u : Block.Fiber n) :
    displacement s m i j w u ≤ displacement s m i j w v + displacement s m i j v u := by
  unfold displacement
  rw [← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (fiberCost_nonneg _ _) (Real.exp_pos _).le)
  apply Finset.sum_le_sum
  intro e _
  rw [chord,chord,chord,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.exp_pos _).le

omit [NeZero n] in
theorem displacement_continuous (s m : ℝ) (i j : Slot n) (v : Block.Fiber n) :
    Continuous (fun w => displacement s m i j w v) := by
  have ha : Continuous adMatrix := by
    apply continuous_matrix
    intro k r
    exact Complex.continuous_ofReal.comp (ActualU1SourceWellDefinedU01.adjColor_continuous k r)
  exact continuous_const.mul (continuous_finset_sum _ (fun e _ =>
    continuous_const.mul (((ha.comp (continuous_apply e)).sub continuous_const).norm)))

/-- Continuous on every hybrid point and equal to the actual adjoint-overlap
Schur entry wherever the conditional weight is positive. -/
theorem any_hybrid (e : Even n) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (hp : 0 < partition β m V) (i j : Slot n) :
    ∃ G : Block.Fiber n → ℂ, Continuous G ∧
      (∀ w, gaugeDensity β (rebuild V w) ≠ 0 → G w = responseMatrix β m (rebuild V w) i j) ∧
      ∀ w v, ‖G w - G v‖ ≤ 2 * displacement d.rate m i j w v := by
  let p := fun w => gaugeDensity β (rebuild V w) ≠ 0
  obtain ⟨w,hw⟩ := (partition_pos e hm β V).mp hp
  letI : Nonempty (Subtype p) := ⟨⟨w,hw⟩⟩
  exact complex_extension (p:=p) (displacement_diag d.rate m i j)
    (displacement_symm d.rate m i j) (displacement_triangle d.rate m i j)
    (displacement_continuous d.rate m i j) (fun v => responseMatrix β m (rebuild V v) i j)
    (fun _ _ hv hu => fiber_response hv hu hm hM hd i j)

end XuGap.Su2Construction.Quartic
end
