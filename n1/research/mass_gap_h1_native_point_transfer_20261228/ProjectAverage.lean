import D4Bridge.AverageSector

/-! It suffices to compare one weighted sum. The common unrotated input can be unbounded and the periodic functional need not be invariant. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {G E T X : Type} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [AddCommGroup X] [Module ℂ X]
    (R : NeutralRing G E T X)
variable {I J : Type} [FiniteDimensional ℂ T]
    {P : Separated I E} {Q : Separated J T} (S : RotationRule R)
    (M : MovingProbes P (atTop : Filter ℝ)) (N : MovingProbes Q (atTop : Filter ℝ))

def RotationRule.project : Module.End ℂ E :=
  ∑ i, S.coeff i • R.act (S.nodes i)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ T] in
theorem project_apply (x : E) :
    RotationRule.project R S x = ∑ i, S.coeff i • R.act (S.nodes i) x := by
  simp [RotationRule.project,LinearMap.sum_apply]

omit [FiniteDimensional ℂ T] in
theorem project_neutral [MeasurableMul G] (x : E) :
    RotationRule.project R S x ∈ fixedFields R := by
  rw [project_apply]
  exact S.neutral x

def projectedChecks (move : J → I) (r : I → ℝ → ℂ) (v D : ℝ → E) : Prop :=
  (∀ i ∈ probeList P, Tendsto (fun t => r i t - M.read t i (v t)) atTop (𝓝 0)) ∧
  (∀ i ∈ comparisonRows (P := P) (Q := Q) move, Tendsto
    (fun t => r i t - M.read t i (RotationRule.project R S (D t))) atTop (𝓝 0)) ∧
  (∀ j ∈ probeList Q, ∀ k, ∀ᶠ t in atTop,
    N.read t j (R.q (Module.finBasis ℂ E k)) = -M.read t (move j) (Module.finBasis ℂ E k)) ∧
  (∀ j ∈ probeList Q, Tendsto (r (move j)) atTop (𝓝 0))

theorem projected_limits {move : J → I} {r : I → ℝ → ℂ} {v D : ℝ → E}
    (h : projectedChecks R S M N move r v D) :
    Tendsto (fun t => v t - RotationRule.project R S (D t)) atTop (𝓝 0) ∧
    Tendsto (fun t => R.q (RotationRule.project R S (D t))) atTop (𝓝 0) := by
  obtain ⟨hu,hv,hw,hc⟩ := h
  exact ⟨moving_equal M hu (fun i hi => hv i (Finset.mem_union_left _ hi)),
    moving_closed M N R.q move hw (a := r)
      (fun j hj => hv (move j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))) hc⟩

#print axioms XuGap.NativeSchwartz.RotationRule.project
#print axioms XuGap.NativeSchwartz.project_apply
#print axioms XuGap.NativeSchwartz.project_neutral
#print axioms XuGap.NativeSchwartz.projectedChecks
#print axioms XuGap.NativeSchwartz.projected_limits
end XuGap.NativeSchwartz
