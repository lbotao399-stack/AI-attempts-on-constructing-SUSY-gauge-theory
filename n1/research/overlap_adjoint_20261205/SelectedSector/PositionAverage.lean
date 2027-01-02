import SelectedSector.PositionGrid

/-! Strong convergence of a single quadrature with a moving ket.
Integrability uses the L1 norm of the source test. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}

theorem transport_vary (S : JointSpectrum H) (A : H →L[ℂ] H)
    {a : ℕ → H} {u : H} (ha : Tendsto a atTop (𝓝 u))
    {x : ℕ → Momentum} {y : Momentum} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => S.transport (x n) A (a n)) atTop (𝓝 (S.transport y A u)) := by
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp ha).const_mul ‖A‖
  rw [mul_zero] at h
  have ht := h.add (tendsto_iff_norm_sub_tendsto_zero.mp
    (((S.transport_cont A u).tendsto y).comp hx))
  rw [zero_add] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S.transport (x n) A u) _).trans ?_
  rw [←map_sub]
  exact add_le_add ((S.transport (x n) A).le_of_opNorm_le (S.transport_bound _ _) _) le_rfl

variable [CompleteSpace H]

theorem grid_limit (M : OriginalU06HeatFamily851 S) (t : ℝ) (f : SpaceTest)
    {a : ℕ → H} {u : H} (ha : Tendsto a atTop (𝓝 u)) :
    Tendsto (fun n => ∑ p ∈ (positionGrid n).range, cellWeight n p f •
      S.transport (jointVector p) (M.matrix t) (a n)) atTop (𝓝 (hot M t f u)) := by
  obtain ⟨B,hB⟩ := ha.norm.bddAbove_range
  let g (n : ℕ) (x : Momentum) :=
    f x • S.transport (jointVector (positionGrid n x)) (M.matrix t) (a n)
  suffices Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (hot M t f u)) from
    this.congr' (Eventually.of_forall fun n => cell_formula n f
      (fun p => S.transport (jointVector p) (M.matrix t) (a n)))
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖f x‖ * (‖M.matrix t‖*B)) ?_ (f.integrable.norm.mul_const _) ?_ ?_
  · intro n
    exact f.continuous.aestronglyMeasurable.smul
      ((((S.transport_cont _ _).comp jointVector.continuous).stronglyMeasurable.comp_measurable
        (positionGrid n).measurable).aestronglyMeasurable)
  · intro n
    filter_upwards with x
    unfold g
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left
      (((S.transport _ _).le_of_opNorm_le (S.transport_bound _ _) _).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (hB (mem_range_self n)) (norm_nonneg _)
  · filter_upwards with x
    exact tendsto_const_nhds.smul (transport_vary _ _ ha (positionGrid.limit x))

#print axioms XuGap.SelectedSector.transport_vary
#print axioms XuGap.SelectedSector.grid_limit
end XuGap.SelectedSector
