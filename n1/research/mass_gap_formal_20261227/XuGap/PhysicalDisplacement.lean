import XuGap.ChartSplit

/-!
# The physical two-color identity on each external band

The required matching equation at separation one is explicit.
There is one primitive for all choices of the polarization u.
The endpoint W is read at the inverse external energy.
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
  {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} {c : ℝ} {B Y : H →L[ℂ] H}

def MultipletChart.outside (K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H) :=
  K + C.primitive hx hf (fun E => Real.log E⁻¹)

def MultipletChart.radialPart (x : Spatial) (f : V) (u : WeylPair) (b : V) (c : ℝ) :=
  ∫ t in (0:ℝ)..Real.log c⁻¹,
    C.logM x f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b c t

include hs A in
theorem MultipletChart.physical_identity (hc : 0 < c)
    (unit : C.lineW x s (F.rayCurrent u) 1 c =
      J.rayAct u c (K (conj u) c) + bandAct (Z.spinBandBar c (conj z)) false B + Y) :
    v • (Z.shell.orbit C.primary u c (spaceVector x) +
        Z.shell.orbit C.primary u c (-spaceVector x)) =
      J.rayAct u c (C.outside hx hf K (conj u) c) +
      (bandAct (Z.spinBandBar c (conj z)) false (B + C.radialPart x f u b c) + Y -
        C.lineW x f (F.rayCurrent u) c⁻¹ c) := by
  have m := A.integrated C hx hc (Real.log c⁻¹)
  rw [Real.exp_log (inv_pos.mpr hc)] at m
  rw [C.unit_split hx hs u hc] at unit
  change _ = J.rayAct u c (K (conj u) c + C.primitive hx hf _ (conj u) c) + _
  rw [map_add,map_add]
  simp only [MultipletChart.primitive,LinearMap.coe_mk,AddHom.coe_mk,
    MultipletChart.radialPart]
  linear_combination (norm := abel) unit + m

#print axioms XuGap.MultipletChart.physical_identity

end XuGap
