import PhysicalMatch
import XuGap.ChartMoments

/-!
# The physical chart derivative from the mixed supercharge bracket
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

theorem map_cartesian {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (A : V →ₗ[ℂ] W) (f : D1.Vec → V) (i : Fin 4) :
    A (D1.cart f i) = D1.cart (fun u => A (f u)) i := by
  unfold D1.cart
  split_ifs <;> simp only [map_add,map_sub,map_smul]

theorem same_derivative {H V τ : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : Submodule ℂ H}
    {S S' : Superalgebra U} (same : S' = S) (M : PointMultiplet S V τ)
    (u : D1.Vec) (v : V) : D1.d (sameFields same M) u v = M.deriv u.1 u.2 v := by
  cases same
  rfl

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {encode : Hook.S → τ} {e : ℝ}

def chartRead (C : MultipletChart Z F) (e : ℝ) : V →ₗ[ℂ] Op H :=
  (LinearMap.proj e).comp C.full

theorem generator_eq (same : q.physical = Z.fields.susy) (he : 0 < e) (i : Fin 4) :
    g.omega i e = J.axisMoment i e := by
  apply ContinuousLinearMap.ext
  intro x
  rw [Generators.omega,dif_pos he]
  have h : s.cut.core he.le x = Z.energy.core he.le x := by
    rw [shared_cut q same he.le]
    rfl
  change (q.physical.P i (s.cut.core he.le x) : H) = _
  rw [h,same,Z.moment_vector i he.le]

theorem cart_derivative (same : q.physical = Z.fields.susy) (he : 0 < e) (v : V)
    (i : Fin 4) :
    chartRead C e (D1.cart (fun u => D1.d (sameFields same F) u v) i) =
      g.partialBlock i (C.full v) e := by
  let D : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) := {
    toFun := fun A => translationAction A (C.full v e)
    map_add' := by
      intro A X
      simp only [translationAction,LinearMap.smul_apply,gradedAction_even,mul_add,add_mul]
      module
    map_smul' := by
      intro z A
      simp only [translationAction,LinearMap.smul_apply,gradedAction_even,mul_smul_comm,
        smul_mul_assoc,smul_sub,RingHom.id_apply]
      module }
  have b (u : D1.Vec) :
      chartRead C e (D1.d (sameFields same F) u v) =
        D (D1.spin (fun j => J.axisMoment j e) u) := by
    rw [same_derivative]
    exact C.full_deriv he.le u.1 u.2 v
  rw [map_cartesian]
  simp only [b]
  rw [← map_cartesian,D1.cart_spin,g.partial_apply,generator_eq q same he]
  rfl

theorem chart_derivative (same : q.physical = Z.fields.susy) (C : MultipletChart Z F)
    (he : 0 < e) (i : Fin 4) (v : V) :
    HasLineDerivAt ℝ ((m.tr e).orbit (chartRead C e v))
      (chartRead C e (D1.cart (fun u => D1.d (sameFields same F) u v) i)) 0 (D1.axis i) := by
  have a := g.direction i (C.full v) he 0
  rw [Translations.origin] at a
  have j : D1.axis i = Continuum.basis i := by
    funext l
    simp [D1.axis,Continuum.basis,Pi.single_apply,eq_comm]
  rw [cart_derivative q same he,j]
  exact a

#print axioms XuGap.EnergyUnits.map_cartesian
#print axioms XuGap.EnergyUnits.same_derivative
#print axioms XuGap.EnergyUnits.generator_eq
#print axioms XuGap.EnergyUnits.cart_derivative
#print axioms XuGap.EnergyUnits.chart_derivative
end EnergyUnits
end XuGap
