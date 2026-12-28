import XuGap.PhysicalInitial
import XuGap.CollisionDescent

/-!
# Identification of the flux generators with the two physical actions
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


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

variable {R : RotationFields V} {z : WeylPair}

structure RotationSlot (F : PointMultiplet Z.fields.susy V τ)
    (R : RotationFields V) (u z : WeylPair) : Prop where
  charge : R.q = F.rightHook.q z
  axis : ∀ i, R.p i = F.rightHook.p i (conj u)

variable (C) (k : RotationSlot F R u z)

include k in
theorem RotationSlot.translation (s : V) :
    R.along u s = F.rightHook.direction s u (conj u) := by
  simp only [RotationFields.along,Fin.sum_univ_two,k.axis,HookFrame.p,HookFrame.direction,
    spinColumn,LinearMap.coe_mk,AddHom.coe_mk,spinEval,LinearMap.add_apply,LinearMap.smul_apply]

include k in
theorem RotationSlot.momentum (hc : 0 < c) (s : V) :
    C.full (R.along u s) c = J.rayAct u c (C.full s c) := by
  rw [k.translation,C.ray_action hc.le,JointSpectrum.rayAct,bandAct_translation]

include k in
theorem RotationSlot.read (hc : 0 < c) (ha : SingleParity F false a) :
    C.full (R.q a) c = bandAct (Z.spinBandBar c (conj z)) false (C.full a c) := by
  rw [k.charge,C.polar_bar ha z hc.le]

#print axioms XuGap.RotationSlot.translation
#print axioms XuGap.RotationSlot.momentum
#print axioms XuGap.RotationSlot.read

end XuGap
