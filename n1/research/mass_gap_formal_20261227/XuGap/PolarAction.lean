import XuGap.PolarCurrent

/-!
# The physical half-spin and three-half-spin weights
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable (R : PointLorentz C B)

theorem dottedMap_conj (M : Module.End ℂ WeylPair) (u : WeylPair) :
    dottedMap M (conj u) = conj (M u) := by simp [dottedMap]

theorem scaled_column {M : Module.End ℂ WeylPair} {E : ℝ}
    (h : boostFactor E (1/2) • M u = v) :
    conj v = boostFactor E (1/2) • dottedMap M (conj u) := by
  rw [← h]
  ext i
  simp [dottedMap,boostFactor_conj]

theorem PointLorentz.cart (g : Λ) (w : Momentum) :
    cartRead (fun x => F.J x.1 x.2) (Z.action.position g w) =
      R.act g (cartRead (fun x => F.J x.1 x.2) w) := by
  let W : SpinSlot → V := fun x => F.J x.1 x.2
  have h (u : WeylPair) :
      cartRead W (Z.action.position g (spinRay u)) = (1:ℂ) • R.act g (cartRead W (spinRay u)) := by
    unfold W
    rw [B.position,F.cart_axial,F.cart_axial,R.axial,dottedMap_conj,one_smul]
  exact (cartRead_ext W W _ _ _ h w).trans (one_smul _ _)

theorem PointLorentz.velocity {E : ℝ} (h : boostFactor E (1/2) • B.matrix g u = v)
    (w : Momentum) :
    F.oneForm (Z.action.position g w) (conj v) =
      boostFactor E (1/2) • R.act g (F.oneForm w (conj u)) := by
  rw [F.velocity_cart,F.velocity_cart,scaled_column h,R.cart,map_smul,R.right,
    HookFrame.q_scale,LinearMap.smul_apply,smul_comm]

theorem PointLorentz.ray {E : ℝ} (h : boostFactor E (1/2) • B.matrix g u = v) :
    F.rayCurrent v = boostFactor E (3/2) • R.act g (F.rayCurrent u) := by
  have e := scaled_column h
  rw [F.ray_polar,F.ray_polar,map_smul,R.right,R.axial,e,HookFrame.q_scale,
    LinearMap.smul_apply]
  rw [← h,F.axial_homogeneous,map_smul]
  have k := boostFactor_pow E (1/2) 3
  norm_num at k
  rw [← k]
  module

#print axioms XuGap.dottedMap_conj
#print axioms XuGap.scaled_column
#print axioms XuGap.PointLorentz.cart
#print axioms XuGap.PointLorentz.velocity
#print axioms XuGap.PointLorentz.ray

end XuGap
