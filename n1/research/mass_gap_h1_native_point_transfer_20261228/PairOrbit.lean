import D4Bridge.HullProjection
import D4Bridge.LineCharacter

/-! Diagonal polynomial measurements imply that the paired tensor images span the field space itself. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {m n : ℕ} {A : Λ →* Module.End ℂ V}
theorem pair_hull_top (B : SpinKinematics Z.action) (A : Λ →* Module.End ℂ V)
    (h : ∀ v, ∃ (k : ℕ) (w : Fin k → List SpinEntry) (u : Fin k → V),
      ∀ g, A g v = ∑ i, spinMonomial (B.matrix g) (w i) • u i) :
    pairHull B A = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨k,w,u,hw⟩ := h v
  exact hull_transfer (spin_orbit_injective A) (spin_orbit_action A) (orbit_mem_hull hw)

theorem point_hull_top (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
    (poly : diagonalOrbits C B) : pairHull B (pointAction par det cover) = ⊤ :=
  pair_hull_top B _ (point_expansion par det cover poly)

#print axioms XuGap.NativeSchwartz.pair_hull_top
#print axioms XuGap.NativeSchwartz.point_hull_top
end XuGap.NativeSchwartz
