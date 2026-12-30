import FdRegClaim
import ToVPMean

/-!
# Independent limits on the two reflected configurations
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

open OSInsertion

theorem local_pair {x y : Y} {f g : ℕ → Y → ℝ} (k : IsCompact W)
    (c : ContinuousOn Z (W ×ˢ W)) (a : Localized W x f) (b : Localized W y g) :
    Tendsto (fun ij : ℕ × ℕ =>
      OSInsertion.average (fun z => f ij.1 z.1 * g ij.2 z.2) Z) atTop (𝓝 (Z (x,y))) := by
  apply limit_avg (k.prod k) _ c
  refine ⟨⟨a.at_point,b.at_point⟩,?_,?_⟩
  · intro ij
    have m := a.bump ij.1
    have n := b.bump ij.2
    refine ⟨(m.cont.comp continuous_fst).mul (n.cont.comp continuous_snd),
      fun z => mul_nonneg (m.pos _) (n.pos _),?_,?_⟩
    · intro z hz
      have h := mul_ne_zero_iff.mp (show f ij.1 z.1 * g ij.2 z.2 ≠ 0 from hz)
      exact ⟨m.supp h.1,n.supp h.2⟩
    change (∫ z : Y × Y, f ij.1 z.1 * g ij.2 z.2 ∂(volume.prod volume)) = 1
    rw [integral_prod_mul,m.unit,n.unit,one_mul]
  intro ε h
  rw [← prod_atTop_atTop_eq]
  filter_upwards [(a.shrink ε h).prod_mk (b.shrink ε h)] with ij j z hz
  have l := mul_ne_zero_iff.mp hz
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨j.1 z.1 l.1,j.2 z.2 l.2⟩

#print axioms FieldReconstruction.local_pair
end FieldReconstruction
