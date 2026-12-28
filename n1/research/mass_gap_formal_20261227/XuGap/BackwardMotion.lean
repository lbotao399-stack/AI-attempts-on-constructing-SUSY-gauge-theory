import XuGap.BackError

/-!
# Opposite chirality from the original unfiltered displacement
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

include M hs k in
theorem PhysicalMatch.backward (hc : 0 < c) :
    (conj v * Complex.I) • (Z.shell.orbit C.secondary (conj u) c (spaceVector x) +
        Z.shell.orbit C.secondary (conj u) c (-spaceVector x)) =
      J.rayAct u c (adjoint (C.outside hx hf K (conj u) c)) +
        (Complex.I • bandAct (Z.spinBandQ c (conj z)) false
          (adjoint (h.B c) + adjoint (C.radialPart x f u b c)) +
          J.rayAct u c (adjoint (h.Y c)) - adjoint (C.lineW x f (F.rayCurrent u) c⁻¹ c)) := by
  have a := congrArg adjoint (C.physical_identity hx hf hs M hc (K := K) (h.unit c hc))
  rw [map_smulₛₗ,map_add,k.orbit u hc.le,k.orbit u hc.le,← smul_add,smul_smul,
    map_add,map_sub,map_add,Z.ray_adjoint u hc.le,Z.ray_adjoint u hc.le,
    bandAct_adjoint,Z.bar_adjoint,map_add] at a
  exact a

include M hs k in
theorem PhysicalMatch.back_identity (hw : spaceVector x = (1/2:ℝ) • w)
    (hc : 0 < c) (hδ : 0 < δ) (χ : CompactTransfer) :
    shellRead (χ.root (conj v * Complex.I) ((δ*c) • pauliFlip w)).test (δ*c)
        (Z.shell.reflect.orbit C.secondary (conj u) c) -
      Z.shell.reflect.gradient (reverseGradient (C.outside hx hf K)) u
        (χ.directional (spinRay (conj u))).test c δ =
      h.backError χ.reflect f b c δ := by
  have a := congrArg (Z.shell.bandRead χ.reflect.test c δ)
    (h.backward hx M hf hs k hc)
  rw [hw,Z.back_root χ hc hδ,map_add,Z.back_gradient χ hc hδ,map_sub,map_add,
    map_smul,Z.read_charge χ.reflect (Z.spin_family (conj z)).1 hc,
    map_add,MultipletChart.back_integral hx M] at a
  rw [a,add_sub_cancel_left]
  rfl

#print axioms XuGap.PhysicalMatch.backward
#print axioms XuGap.PhysicalMatch.back_identity

end XuGap
