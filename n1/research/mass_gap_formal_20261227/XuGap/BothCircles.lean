import XuGap.BackwardMotion
import XuGap.CircleInputs

/-!
# Both orientations from the single physical collision

Reversing the charge contributes the factor i to the reflected
root coefficient. Its nonvanishing is all the inverse will require.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {s f b : V} {v : ℂ} {u z : WeylPair}
  {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} {w : Momentum} {R S : ℝ} {χ : CompactTransfer}
open ContinuousLinearMap
variable {c δ : ℝ}

theorem PhysicalCircle.reflected (A : CapLift Z.action) (k : C.realTests)
    (d : PhysicalCircle C v w) :
    Z.shell.reflect.RootedGradient S C.secondary (conj v * Complex.I) (pauliFlip w) := by
  refine ⟨reverseGradient (C.outside d.nonzero d.scalar d.K),?_⟩
  intro a
  obtain ⟨u,rfl⟩ : ∃ u, a = conj u := ⟨conj a,by simp⟩
  intro hu hw χ hχ
  rw [starRingEnd_self_apply]
  obtain ⟨R,p⟩ := χ.reflect.patch _ (χ.flipped_patch u hχ)
  rw [← pauliFlip_ray,pauliFlip_axis] at hu
  rw [← pauliFlip_ray,pauliFlip.inner_map_map] at hw
  obtain ⟨z,b,hz,M,⟨L⟩,⟨h⟩⟩ := d.data u (by simpa using hu) hw
  apply (h.back_estimate A d.nonzero hz M L p (S := S)).congr
  intro E he _ δ hd _
  exact (h.back_identity d.nonzero M d.scalar d.centered k d.vector he hd χ).symm

def PhysicalCircles (C : MultipletChart Z F) (v : ℂ) : Prop :=
  ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → Nonempty (PhysicalCircle C v w)

theorem PhysicalCircles.both (A : CapLift Z.action) (k : C.realTests) (h : PhysicalCircles C v) :
    (∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → Z.shell.RootedGradient S C.primary v w) ∧
      ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
        Z.shell.reflect.RootedGradient S C.secondary (conj v * Complex.I) w := by
  refine ⟨fun w hw ht => (Classical.choice (h w hw ht)).rooted A,fun w hw ht => ?_⟩
  have a := (Classical.choice (h (pauliFlip w) (by rw [pauliFlip.norm_map,hw])
    (by simp [pauliFlip_axis,ht]))).reflected A k (S := S)
  rwa [pauliFlip_twice] at a

#print axioms XuGap.PhysicalCircle.reflected
#print axioms XuGap.PhysicalCircles.both

end XuGap
