import XuGap.HighSpan
import XuGap.LineFrame

/-!
# From the identity at separation one to the measured error

All three estimates refer to the unmodified fields and projection
of the given sector. The spacelike line and charge are the same
in the matching condition, displacement and radial integral.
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

structure PhysicalMatch (C : MultipletChart Z F) (x : Spatial) (s : V) (u z : WeylPair)
    (K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H) where
  B : ℝ → H →L[ℂ] H
  Y : ℝ → H →L[ℂ] H
  even : FixedPrimitive Z u B
  high : Y ∈ oddPrimitives Z
  unit : ∀ c : ℝ, 0 < c → C.lineW x s (F.rayCurrent u) 1 c =
    J.rayAct u c (K (conj u) c) + bandAct (Z.spinBandBar c (conj z)) false (B c) +
      J.rayAct u c (Y c)

variable (A : CapLift Z.action) (h : PhysicalMatch C x s u z K)
    (hx : x ≠ 0) (hz : spinRay (conj z) 0 = 1)
    (M : MovingSite F x u z f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)
    (L : LineFrame C x u f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)

include A hx hz M L in
theorem PhysicalMatch.error (p : TransferPatch χ (spinRay u) R) :
    ShellEstimate J.interior (Z.fields.vacuum : H) S (7/2) (1/2)
      (displacementError (fun E => Z.spinBandBar E (conj z))
        (Z.shell.read χ.test h.B) (C.outerM χ x f u b)
        (Z.shell.read χ.test (J.nullDerivative u h.Y)) (C.outerW χ x f u)) := by
  have r := (MultipletChart.radialM M hx A L.frame.lab p (L.even hx) (S := S)).integrate
    (fun E _ => (J.interior_band E).contraction)
  have t := ((h.even.shell A p).add r).variation (fun E => Z.spinBandBar E (conj z)) false
    (fun E he _ => ⟨(Z.spin_cost he.le hz).2,(Z.spin_ground (conj z) he).2,
      (Z.spin_interior (conj z) he).2⟩)
  rw [show (3:ℝ)+1/2 = 7/2 by norm_num] at t
  have k := oddPrimitives.shell A p h.high (s := S)
  have d := MultipletChart.endpointW hx L.lab.scalar L.lab.current p (S := S)
  exact (t.add (k.weaken le_rfl (by norm_num))).sub (d.weaken le_rfl (by norm_num))

#print axioms XuGap.PhysicalMatch.error

end XuGap
