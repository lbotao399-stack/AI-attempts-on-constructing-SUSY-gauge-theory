import GradedLabels
import LocalBounds.PhysicalHook

/-!
# The compact derivative law from translations of single labels
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Submodule ℂ H} {S : Superalgebra U}

theorem smear_derivative (M : PointMultiplet S V τ) (t : τ) (p : Bool) (i : Fin 4) (v : V) :
    M.smear t p (D1.partialField M i v) =
      translationAction (S.P i) (M.smear t p v) := by
  let L : Module.End ℂ V →ₗ[ℂ] Module.End ℂ U := {
    toFun := fun Y => M.smear t p (Y v)
    map_add' := fun A B => map_add (M.smear t p) (A v) (B v)
    map_smul' := fun z A => map_smul (M.smear t p) z (A v) }
  let K : Module.End ℂ U →ₗ[ℂ] Module.End ℂ U := {
    toFun := fun X => translationAction X (M.smear t p v)
    map_add' := by
      intro X Y
      simp only [translationAction,LinearMap.smul_apply,gradedAction_even,mul_add,add_mul]
      module
    map_smul' := by
      intro z X
      simp only [translationAction,LinearMap.smul_apply,gradedAction_even,mul_smul_comm,
        smul_mul_assoc,smul_sub,RingHom.id_apply]
      module }
  have h (u : D1.Vec) : L (D1.d M u) = K (D1.spin S.P u) :=
    M.hd t p u.1 u.2 v
  change L (D1.cart (D1.d M) i) = K (S.P i)
  rw [map_cartesian]
  simp only [h]
  rw [← map_cartesian,D1.cart_spin]

theorem smear_same {S' : Superalgebra U} (same : S' = S) (F : PointMultiplet S V τ)
    (t : τ) (p : Bool) (v : V) :
    (sameFields same F).smear t p v = F.smear t p v := by
  cases same
  rfl

variable [CompleteSpace H] {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace L] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} {A : SpinMultiplet C B R}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {encode : Hook.S → τ} (D : GradedLabels A P q encode)

include D in
theorem GradedLabels.translates (same : q.physical = Z.fields.susy)
    (loc : (resolved P).Local g q.positive hookTests)
    (p : Bool) {f : Hook.S} (hf : HasCompactSupport f.val) (i : Fin 4) (v : V) :
    (sameFields same F).smear (encode f) p (D1.partialField (sameFields same F) i v) =
      -(sameFields same F).smear (encode (Hook.D i f)) p v := by
  have hf₀ : f ∈ hookTests.compact := hf
  have hf₁ := hookTests.deriv_mem i hf₀
  let E := (resolved P).build g q.positive hookTests loc
  have h := E.translates g i (D.label p v) hf₀
  rw [E.read_eq _ hf₀,E.read_eq _ hf₁] at h
  unfold E at h
  rw [(resolved P).generator,(resolved P).generator,resolved_read P q,resolved_read P q] at h
  rw [smear_derivative,smear_same,smear_same]
  rw [← D.smear p v ⟨f,hf₀⟩,← D.smear p v ⟨Hook.D i f,hf₁⟩]
  exact congrArg Continuum.Ops.act h

include D in
theorem GradedLabels.derivative (same : q.physical = Z.fields.susy)
    (loc : (resolved P).Local g q.positive hookTests)
    (f : Hook.S) (hf : f ∈ Hook.compactTests) (i : Fin 4) (v : V) :
    D1.tested (sameFields same F) (encode f) (D1.partialField (sameFields same F) i v) =
      -D1.tested (sameFields same F) (encode (Hook.D i f)) v := by
  have supp : HasCompactSupport f.val := hf
  unfold D1.tested
  rw [D.translates same loc false supp,D.translates same loc true supp]
  abel

#print axioms XuGap.EnergyUnits.smear_derivative
#print axioms XuGap.EnergyUnits.smear_same
#print axioms XuGap.EnergyUnits.GradedLabels.translates
#print axioms XuGap.EnergyUnits.GradedLabels.derivative
end EnergyUnits
end XuGap
