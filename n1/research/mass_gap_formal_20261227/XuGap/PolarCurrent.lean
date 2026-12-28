import XuGap.PointLorentz

/-!
# The two components of the fermionic one-form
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

variable {C} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}

theorem PointMultiplet.axial_homogeneous (F : PointMultiplet Z.fields.susy V τ)
    (u d : WeylPair) (c a : ℂ) :
    F.axialState (c • u,a • d) = (c*a) • F.axialState (u,d) := by
  simp only [PointMultiplet.axialState,map_smul,LinearMap.smul_apply,smul_smul,mul_comm a c]

theorem PointMultiplet.ray_polar (F : PointMultiplet Z.fields.susy V τ) (u : WeylPair) :
    F.rayCurrent u = F.c₁ • F.rightHook.q (conj u) (F.axialState (u,conj u)) := by
  rw [F.slot_ray,F.axial_eval]
  simp only [spinEval,PointMultiplet.slotA,map_add,map_smul]
  module

theorem PointMultiplet.velocity_cart (F : PointMultiplet Z.fields.susy V τ)
    (w : Momentum) (d : WeylPair) :
    F.oneForm w d = F.c₁ • F.rightHook.q d (cartRead (fun x => F.J x.1 x.2) w) := by
  simp only [PointMultiplet.c₁,PointMultiplet.oneForm,HookFrame.q,spinColumn,spinEval,
    LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,LinearMap.add_apply,
    PointMultiplet.rightHook,cartRead]
  module

theorem PointMultiplet.cart_axial (F : PointMultiplet Z.fields.susy V τ) (u : WeylPair) :
    cartRead (fun x => F.J x.1 x.2) (spinRay u) = F.axialState (u,conj u) := by
  rw [cartRead_ray,F.axial_eval]
  rfl

theorem PointMultiplet.velocity_polar (F : PointMultiplet Z.fields.susy V τ)
    (t d : WeylPair) :
    F.oneForm (spinRay t) d = F.c₁ • F.rightHook.q d (F.axialState (t,conj t)) := by
  rw [F.velocity_cart,F.cart_axial]

#print axioms XuGap.PointMultiplet.axial_homogeneous
#print axioms XuGap.PointMultiplet.ray_polar
#print axioms XuGap.PointMultiplet.velocity_cart
#print axioms XuGap.PointMultiplet.cart_axial
#print axioms XuGap.PointMultiplet.velocity_polar

end XuGap
