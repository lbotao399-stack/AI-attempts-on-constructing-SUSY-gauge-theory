import XuGap.RootBand

/-!
# Integrated displacement under the physical transfer test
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

variable {u z : WeylPair} {s f b : V} {v : ℂ}
  (hx : x ≠ 0) (hf : SingleParity F false f)
  (hs : C.Centered s f v)
  (A : MovingSite F x u z f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)
  {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} {c : ℝ} {B Y : ℝ → H →L[ℂ] H}
  {w : Momentum} {δ : ℝ} (χ : CompactTransfer)

def MultipletChart.outerM (x : Spatial) (f : V) (u : WeylPair) (b : V) (c δ t : ℝ) :=
  Z.shell.bandRead χ.test c δ
    (C.logM x f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b c t)

def MultipletChart.outerW (x : Spatial) (f : V) (u : WeylPair) (c δ : ℝ) :=
  Z.shell.bandRead χ.test c δ (C.lineW x f (F.rayCurrent u) c⁻¹ c)

include A in
theorem MultipletChart.outer_integrable (hx : x ≠ 0) (c δ : ℝ) :
    IntervalIntegrable (C.outerM χ x f u b c δ) volume 0 (Real.log c⁻¹) :=
  tested_integrable (Z.shell.bandRead χ.test c δ)
    ((A.logM_cont C hx c).intervalIntegrable _ _)

include A in
theorem MultipletChart.read_radial (hx : x ≠ 0) (c δ : ℝ) :
    Z.shell.bandRead χ.test c δ (C.radialPart x f u b c) =
      radialSum (C.outerM χ x f u b) c δ :=
  ((Z.shell.bandRead χ.test c δ).intervalIntegral_comp_comm
    ((A.logM_cont C hx c).intervalIntegrable _ _)).symm

include hs A in
theorem MultipletChart.measured_identity (hw : spaceVector x = (1/2:ℝ) • w)
    (hc : 0 < c) (hδ : 0 < δ)
    (unit : C.lineW x s (F.rayCurrent u) 1 c =
      J.rayAct u c (K (conj u) c) + bandAct (Z.spinBandBar c (conj z)) false (B c) + Y c) :
    shellRead (χ.root v ((δ*c) • w)).test (δ*c) (Z.shell.orbit C.primary u c) -
      Z.shell.gradient (C.outside hx hf K) (conj u) (χ.directional (spinRay u)).test c δ =
      displacementError (fun E => Z.spinBandBar E (conj z))
        (Z.shell.read χ.test B) (C.outerM χ x f u b) (Z.shell.read χ.test Y)
        (C.outerW χ x f u) c δ := by
  have h := congrArg (Z.shell.bandRead χ.test c δ) (C.physical_identity hx hf hs A hc unit)
  rw [hw,Z.read_root χ hc hδ,map_add,Z.read_gradient χ hc hδ,
    map_sub,map_add,Z.read_charge χ (Z.spin_family (conj z)).2 hc,
    map_add,C.read_radial A χ hx] at h
  rw [h,add_sub_cancel_left]
  rfl

#print axioms XuGap.MultipletChart.outer_integrable
#print axioms XuGap.MultipletChart.read_radial
#print axioms XuGap.MultipletChart.measured_identity

end XuGap
