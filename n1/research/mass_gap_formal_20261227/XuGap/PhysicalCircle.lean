import XuGap.PhysicalMatch

/-!
# One common gradient on the physical circle

The initial identity is an equality of operators on energy cuts.
It is independent of the transfer test and its relative scale.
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

structure PhysicalCircle (C : MultipletChart Z F) (v : ℂ) (w : Momentum) where
  x : Spatial
  nonzero : x ≠ 0
  vector : spaceVector x = (1/2:ℝ) • w
  s : V
  f : V
  scalar : SingleParity F false f
  centered : C.Centered s f v
  K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H
  data : ∀ u, spinRay u 0 = 1 → ⟪w,spinRay u⟫_ℝ = 0 →
    ∃ z b, spinRay (conj z) 0 = 1 ∧
      MovingSite F x u z f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b ∧
      Nonempty (LineFrame C x u f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b) ∧
      Nonempty (PhysicalMatch C x s u z K)

theorem PhysicalCircle.rooted (A : CapLift Z.action) (d : PhysicalCircle C v w) :
    Z.shell.RootedGradient S C.primary v w := by
  refine ⟨C.outside d.nonzero d.scalar d.K,fun u hu hw χ k => ?_⟩
  obtain ⟨R,p⟩ := χ.patch _ k
  obtain ⟨z,b,hz,M,⟨L⟩,⟨h⟩⟩ := d.data u hu hw
  apply (h.error A d.nonzero hz M L p (S := S)).congr
  intro E he _ δ hd _
  exact (C.measured_identity d.nonzero d.scalar d.centered M χ d.vector he hd
    (K := d.K) (B := h.B) (Y := J.nullDerivative u h.Y) (h.unit E he)).symm

#print axioms XuGap.PhysicalCircle.rooted

end XuGap
