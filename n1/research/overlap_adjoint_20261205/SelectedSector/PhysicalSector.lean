import SelectedSector.RealRank
import SelectedSector.SumGraph
import SelectedSector.SquareGraph
import SelectedSector.Application
import XuGap.SectorWard

/-! A single bound for all vectors in the selected sector, and
all four actual charges on its own dense domain. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2400000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {ι L : Type} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (Z : ContinuumSector S L ι)

structure PhysicalSector (Z : ContinuumSector S L ι) (d : ℝ) : Prop where
  positive : 0 < d
  zero : Z.fields.susy.P 0 Z.fields.vacuum = 0
  vacuum : ∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧
    Z.fields.susy.bar i Z.fields.vacuum = 0
  projection : ∀ x : H, S.cut d x = ⟪(Z.fields.vacuum:H),x⟫_ℂ • (Z.fields.vacuum:H)
  support : ∀ p ∈ jointSupport S.μ, 0 ≤ p.1 ∧ (p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
  witness : ∃ v : S.resolution.smooth, v ≠ 0 ∧ Z.fields.grade.core v = -v ∧
    Function.Injective (realEvaluation Z v) ∧
    Module.finrank ℝ (LinearMap.range (realEvaluation Z v)) = 4 ∧
    ∀ u, spinRay u 0 * d^2 * ‖v‖^4 ≤
      ‖realEvaluation Z v u‖^2 * (⟪v,Z.fields.susy.P 0 v⟫_ℂ).re
  adjoint : ∀ u x y, ((chiral Z u).closure S.resolution.dense).Dual x y ↔
      ((chiral Z u).reverse.closure S.resolution.dense).Rel x y
  selfadjoint : ∀ u x y, ((hermitian Z u).closure S.resolution.dense).Dual x y ↔
      ((hermitian Z u).closure S.resolution.dense).Rel x y
  graph : ∀ u x y, ((hermitian Z u).closure S.resolution.dense).Rel x y ↔
    ∃ p q : H, ((chiral Z u).closure S.resolution.dense).Rel x p ∧
      ((chiral Z u).reverse.closure S.resolution.dense).Rel x q ∧ p+q = y
  square : ∀ u x z, (∃ y, ((hermitian Z u).closure S.resolution.dense).Rel x y ∧
      ((hermitian Z u).closure S.resolution.dense).Rel y z) ↔
    ∀ {e : ℝ}, 0 ≤ e → (2:ℂ) • S.rayMoment e u x = S.cut e z
  kernel : ∀ u, u ≠ 0 → ∀ x, ((hermitian Z u).closure S.resolution.dense).Rel x 0 ↔
    x ∈ Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H)

theorem physical (hd : 0 < d) (hz : S.HP d = 0)
    (hv : ∃ v : S.resolution.smooth, v ≠ 0 ∧ Z.fields.grade.core v = -v) :
    PhysicalSector Z d := by
  have hm := (Z.vacuum_range_mass hd hz).2
  obtain ⟨v,hn,hg⟩ := hv
  refine ⟨hd,Z.ground_energy,Z.vacuum_susy,?_,fun p hp =>
    ⟨(norm_nonneg _).trans (S.support_future p hp),hm p hp⟩,
    ⟨v,hn,hg,odd_separates Z hd hm v hg hn,real_rank Z hd hm v hg hn,
      odd_bound Z hm v hg⟩,charge_adjoint Z,charge_selfadjoint Z,charge_parts Z,
    square_graph Z,fun _ hu => charge_kernel Z hd hm hu⟩
  intro x
  rw [S.cut_kernel hd.le x (by rw [hz,ContinuousLinearMap.zero_apply])]
  exact S.vacuum_projection Z.fields.vacuum Z.fields.normalized Z.ground Z.unique x

#print axioms XuGap.SelectedSector.PhysicalSector
#print axioms XuGap.SelectedSector.physical
end XuGap.SelectedSector
