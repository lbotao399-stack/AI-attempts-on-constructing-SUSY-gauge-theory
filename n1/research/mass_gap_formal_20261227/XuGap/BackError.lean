import XuGap.ReflectedRead

/-!
# Estimate on the adjoint side of the displacement

The strict bound is proved anew for the adjoint primitive and both
adjoint endpoint fields. The adjoint of the charge is the other
member of the supersymmetry pair.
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
variable (A : CapLift Z.action) (h : PhysicalMatch C x s u z K)
    (hx : x ≠ 0) (hz : spinRay (conj z) 0 = 1)
    (M : MovingSite F x u z f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)
    (L : LineFrame C x u f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)
    (hf : SingleParity F false f) (hs : C.Centered s f v) (k : C.realTests)

def PhysicalMatch.backError (χ : CompactTransfer) (f b : V) (c δ : ℝ) :=
  Complex.I • bandAct (Z.spinBandQ c (conj z)) false
    (Z.shell.read χ.test (adjointSlice h.B) c δ + radialSum (C.backM χ x f u b) c δ) +
    Z.shell.read χ.test (J.nullDerivative u (adjointSlice h.Y)) c δ - C.backW χ x f u c δ

include A hx hz M L in
theorem PhysicalMatch.back_estimate (p : TransferPatch χ (spinRay u) R) :
    ShellEstimate J.interior (Z.fields.vacuum : H) S (7/2) (1/2) (h.backError χ f b) := by
  have r := (L.back_radial hx M A p (S := S)).integrate
    (fun E _ => (J.interior_band E).contraction)
  have t := ((h.even.reverse.shell A p).add r).variation (fun E => Z.spinBandQ E (conj z)) false
    (fun E he _ => ⟨(Z.spin_cost he.le hz).1,(Z.spin_ground (conj z) he).1,
      (Z.spin_interior (conj z) he).1⟩)
  rw [show (3:ℝ)+1/2 = 7/2 by norm_num] at t
  have y := oddPrimitives.shell A p (oddPrimitives.reverse h.high) (s := S)
  have d := L.back_endpoint hx p (S := S)
  exact ((t.const_smul Complex.I).add
    (y.weaken le_rfl (by norm_num))).sub (d.weaken le_rfl (by norm_num))

#print axioms XuGap.PhysicalMatch.back_estimate

end XuGap
