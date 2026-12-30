import FdRegClaim

/-!
# Disintegrating just the two Euclidean configurations of one product
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {Y : Type} [MeasureSpace Y] [MetricSpace Y] [OpensMeasurableSpace Y]
  [IsFiniteMeasureOnCompacts (volume : Measure Y)] [SecondCountableTopology Y]
  [SFinite (volume : Measure Y)] {W : Set Y} {Z : Y × Y → ℂ} {p q : Y → ℂ}

def testedRow {X : Type} [MeasureSpace X] (Z : X × X → ℂ) (p : X → ℂ) (y : X) : ℂ :=
  ∫ x, conj (p x) * Z (x,y)

theorem pair_fubini (k : IsCompact W) (z : ContinuousOn Z (W ×ˢ W))
    (a : Continuous p) (c : Function.support p ⊆ W)
    (d : Continuous q) (e : Function.support q ⊆ W) :
    reflectedMean Z p q = ∫ y, q y * testedRow Z p y := by
  have i : Integrable (fun w : Y × Y => conj (p w.1) * q w.2 * Z w) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := W ×ˢ W) ?_).mp
      ((((a.comp continuous_fst).star.mul (d.comp continuous_snd)).continuousOn.mul z
        ).integrableOn_compact (k.prod k))
    intro w hw
    exact ⟨c (show p w.1 ≠ 0 from fun h => hw (by simp [h])),
      e (show q w.2 ≠ 0 from fun h => hw (by simp [h]))⟩
  unfold reflectedMean
  refine (integral_prod_symm _ i).trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (∫ x, conj (p x) * q y * Z (x,y)) = q y * (∫ x, conj (p x) * Z (x,y))
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

omit [SecondCountableTopology Y] [SFinite (volume : Measure Y)] in
theorem row_continuous (k : IsCompact W) (z : ContinuousOn Z (W ×ˢ W))
    (a : Continuous p) (c : Function.support p ⊆ W) : ContinuousOn (testedRow Z p) W := by
  obtain ⟨M,m⟩ := (k.prod k).exists_bound_of_continuousOn z
  have b : Integrable p := (integrableOn_iff_integrable_of_support_subset c).mp
    (a.continuousOn.integrableOn_compact k)
  intro y hy
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun u x => conj (p x) * Z (x,u)) (f := fun x => conj (p x) * Z (x,y))
    (fun x => ‖p x‖ * M) ?_ ?_ (b.norm.mul_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have j : ContinuousOn (fun x => Z (x,u)) W :=
      z.comp (continuous_id.prodMk continuous_const).continuousOn fun _ h => ⟨h,hu⟩
    have i : Integrable (fun x => conj (p x) * Z (x,u)) := by
      refine (integrableOn_iff_integrable_of_support_subset (s := W) ?_).mp
        ((a.star.continuousOn.mul j).integrableOn_compact k)
      intro x hx
      exact c (show p x ≠ 0 from fun h => hx (by simp [h]))
    exact i.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    refine Eventually.of_forall fun x => ?_
    by_cases h : p x = 0
    · simp [h]
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (m (x,u) ⟨c h,hu⟩) (norm_nonneg _)
  refine Eventually.of_forall fun x => ?_
  by_cases h : p x = 0
  · simp [h]
    exact tendsto_const_nhds
  have j : ContinuousOn (fun t => Z (x,t)) W :=
    z.comp (continuous_const.prodMk continuous_id).continuousOn fun _ e => ⟨c h,e⟩
  exact (j y hy).tendsto.const_mul _

#print axioms FieldReconstruction.testedRow
#print axioms FieldReconstruction.pair_fubini
#print axioms FieldReconstruction.row_continuous
end FieldReconstruction
