import SrbClaim
import SrpRatio

/-!
# Use the loss estimate separately for each chosen test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling
variable {x r : ℕ → ℝ} {δ : ℝ}
open LevelReadings LocalVacuumTests VacuumTestsFree SmoothProfiles
open SectorMoments (Width)
variable {n m : ℕ} {F : Retractions} {D : ℕ → Table n} {w : Window}
variable {S : Schwinger} {o : Ops} {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}

variable {u : ℕ → ℂ} {z : ℂ}

theorem accurate (h : Tendsto x atTop atTop) (a : Accurate x u z) :
    Tendsto u atTop (𝓝 z) := by
  obtain ⟨B,C,t⟩ := a
  have l := (error_zero h C).const_mul B
  rw [mul_zero] at l
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [t] with q b
  rwa [← mul_assoc]

theorem upper (h : Tendsto x atTop atTop) (a : UpperError x u z) :
    HeatLimit.Upper (fun q => (u q).re) z.re := by
  obtain ⟨B,C,t⟩ := a
  have l := (error_zero h C).const_mul B
  rw [mul_zero] at l
  intro c hc
  filter_upwards [t,l.eventually (gt_mem_nhds (sub_pos.mpr hc))] with q b k
  rw [← mul_assoc] at k
  exact (sub_lt_sub_iff_right z.re).mp (b.trans_lt k)

theorem one_side (a : Accurate x u z) : UpperError x u z := by
  obtain ⟨B,C,t⟩ := a
  refine ⟨B,C,?_⟩
  filter_upwards [t] with q b
  exact (Complex.re_le_norm (u q - z)).trans b

#print axioms ShortSchedule.accurate
#print axioms ShortSchedule.upper
#print axioms ShortSchedule.one_side
end ShortSchedule
