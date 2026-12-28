import D4Bridge.FixedEndpoint
import XuGap.PhysicalCircle

/-! Two even estimates on an actual match suffice at fixed transfer.
The odd descendant and the moving endpoint use the existing coarse bounds. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {x : Spatial} {u z : WeylPair} {f b s : V}
    {χ : CompactTransfer} {R : ℝ} {v : ℂ} {w : Momentum}

    {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H}

variable (A : CapLift Z.action) (h : PhysicalMatch C x s u z K)
    (hx : x ≠ 0) (hz : spinRay (conj z) 0 = 1)
    (M : MovingSite F x u z f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)
    (L : LineFrame C x u f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)

include A hx hz M L in
theorem fixed_match (p : TransferPatch χ (spinRay u) R)
    (hB : Z.shell.read χ.test h.B ∈ fixedRadius H 3 (5/2))
    (hM : sharpRadial (C.outerM χ x f u b)) :
    displacementError (fun E => Z.spinBandBar E (conj z))
      (Z.shell.read χ.test h.B) (C.outerM χ x f u b)
      (Z.shell.read χ.test (J.nullDerivative u h.Y)) (C.outerW χ x f u)
        ∈ fixedRadius H (7/2) (5/2) := by
  have a := fixed_integral (MultipletChart.radialM M hx A L.frame.lab p (L.even hx)) hM
  have k := fixed_charge (Q := fun E => Z.spinBandBar E (conj z))
    (fun E he _ => (Z.spin_cost he.le hz).2) ((fixedRadius H 3 (5/2)).add_mem hB a)
  have t := fixed_shell (oddPrimitives.shell A p h.high (s:=1))
  have w := fixed_outerW hx L.lab.scalar L.lab.current p
  exact (fixedRadius H (7/2) (5/2)).sub_mem ((fixedRadius H (7/2) (5/2)).add_mem k t) w

#print axioms XuGap.NativeSchwartz.fixed_match
end XuGap.NativeSchwartz
