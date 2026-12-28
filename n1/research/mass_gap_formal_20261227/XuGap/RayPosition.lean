import XuGap.DottedTypes
import XuGap.SpinRotation

/-!
# Null directions span displacements and transform by spin covariance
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

theorem ray_span : Submodule.span ℝ (range spinRay) = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro y hy
  change y = 0
  by_contra h
  obtain ⟨q,hq,_⟩ := pole_exists h
  exact hq ((Submodule.mem_orthogonal' _ _).mp hy _
    (Submodule.subset_span (mem_range_self (spinLine q))))

theorem SpinKinematics.pair (B : SpinKinematics Z.action) (g : Λ)
    (k : Momentum) (u : WeylPair) :
    ⟪Z.action.onMomenta g k,spinRay (B.matrix g u)⟫_ℝ = ⟪k,spinRay u⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [spinRay_pair,spinRay_pair]
  have a := B.dual g k u (conj u)
  rw [show dottedMap (B.matrix g) (conj u) = conj (B.matrix g u) by
    simp [dottedMap]] at a
  exact a

theorem SpinKinematics.position (B : SpinKinematics Z.action) (g : Λ) (u : WeylPair) :
    Z.action.position g (spinRay u) = spinRay (B.matrix g u) := by
  apply (positionEquiv.injective)
  simp only [positionEquiv_apply]
  apply wave_injective
  intro q
  let p := Z.action.momentum g⁻¹ q
  have hp : Z.action.momentum g p = q := by
    unfold p
    rw [← Z.action.productMomentum,mul_inv_cancel,Z.action.unitMomentum]
  have h := B.pair g (jointVector p) u
  change ⟪jointVector (Z.action.momentum g (splitPosition (jointVector p))),_⟫_ℝ = _ at h
  rw [split_joint,real_inner_comm,real_inner_comm (spinRay u) (jointVector p)] at h
  rw [← hp,Z.action.dual,translationWave,translationWave,← jointVector_pair,
    ← jointVector_pair,h]

#print axioms XuGap.ray_span
#print axioms XuGap.SpinKinematics.pair
#print axioms XuGap.SpinKinematics.position

end XuGap
