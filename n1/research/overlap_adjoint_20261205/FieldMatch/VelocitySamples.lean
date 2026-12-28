import ContinuousOrder

/-!
# The four real components of the Euclidean differential

Sampling the two primitives on the same four real coordinate
vectors suffices. Their evaluation does not depend on an extension
of a tensor outside the tangent plane.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def real_samples (f : FourMomentum → Op H) : FourMomentum →L[ℝ] Op H :=
  ∑ j : Fin 4, ((EuclideanSpace.proj j).comp jointVector).smulRight (f (coordinateAxis j))

theorem samples_apply (f : FourMomentum → Op H) (y : FourMomentum) :
    real_samples f y = ∑ j : Fin 4, jointVector y j • f (coordinateAxis j) := by
  simp only [real_samples,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

theorem samples_exact (f : FourMomentum →ₗ[ℝ] Op H) (y : FourMomentum) :
    real_samples f y = f y := by
  rw [samples_apply]
  simp_rw [← map_smul,← map_sum]
  have e : (∑ j : Fin 4, jointVector y j • coordinateAxis j) = y := by
    have h := sum_axes (jointVector y)
    have eq : jointVector (∑ j : Fin 4, jointVector y j • coordinateAxis j) = jointVector y := by
      rw [map_sum]
      simp_rw [map_smul]
      exact h
    exact congrArg splitPosition eq
  rw [e]

theorem samples_continuous {X : Type} [TopologicalSpace X] {x : X}
    {f : X → FourMomentum → Op H}
    (h : ∀ j, ContinuousAt (fun y => f y (coordinateAxis j)) x) :
    ContinuousAt (fun y => real_samples (f y)) x := by
  have a (j : Fin 4) := (ContinuousLinearMap.smulRightL ℝ FourMomentum (Op H)
    ((EuclideanSpace.proj j).comp jointVector)).continuous.continuousAt.comp (h j)
  simp only [real_samples,Fin.sum_univ_four]
  exact (((a 0).add (a 1)).add (a 2)).add (a 3)

variable {V τ : Type} [AddCommGroup V] [Module ℂ V] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    (C : MultipletChart Z₀ F) {d : ℝ}

theorem motion_combination (F : PointMultiplet Z₀.fields.susy V τ) (r s : ℝ)
    (w t : Momentum) (v : V) :
    F.motionD (r • w - s • t) v =
      (r:ℂ) • F.motionD w v - (s:ℂ) • F.motionD t v := by
  simp only [F.motion_read,directionRead,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_mul,sub_smul,mul_smul,Finset.smul_sum,
    Finset.sum_sub_distrib]

theorem change_combination (φ : V) (u : WeylPair) {x : FourMomentum} (hx : x.1 ≠ 0)
    (d r s : ℝ) (w t : Momentum) :
    site_change F (sep_order C x d) φ u (r • w - s • t) =
      r • site_change F (sep_order C x d) φ u w - s • site_change F (sep_order C x d) φ u t := by
  simp only [site_change,motion_combination,sep_left C _ _ _ _ _ hx,sep_right C _ _ _ _ _ hx]
  simp only [Complex.coe_smul,smul_add,smul_sub]
  abel

def change_linear (φ : V) (u : WeylPair) {x : FourMomentum} (hx : x.1 ≠ 0) (d : ℝ) :
    Momentum →ₗ[ℝ] Op H where
  toFun := site_change F (sep_order C x d) φ u
  map_add' := by
    intro v w
    simpa using change_combination C φ u hx d 1 (-1) v w
  map_smul' := by
    intro r v
    simpa using change_combination C φ u hx d r 0 v v

def wick_linear (f : Momentum →ₗ[ℝ] Op H) : FourMomentum →ₗ[ℝ] Op H where
  toFun := euclidean_velocity f
  map_add' := by
    intro x y
    rw [euclidean_velocity,Prod.fst_add,Prod.snd_add,show (x.1+y.1,(0:Spatial)) =
      (x.1,0) + (y.1,0) from Prod.ext rfl (zero_add (0:Spatial)).symm]
    simp only [euclidean_velocity,map_add,smul_add]
    abel
  map_smul' := by
    intro r x
    rw [euclidean_velocity,Prod.smul_fst,Prod.smul_snd,show (r • x.1,(0:Spatial)) =
      r • (x.1,(0:Spatial)) from Prod.ext rfl (smul_zero r).symm]
    simp only [euclidean_velocity,map_smul,RingHom.id_apply,smul_sub,smul_comm r]

#print axioms XuGap.EnergyUnits.samples_apply
#print axioms XuGap.EnergyUnits.samples_exact
#print axioms XuGap.EnergyUnits.samples_continuous
#print axioms XuGap.EnergyUnits.motion_combination
#print axioms XuGap.EnergyUnits.change_combination
end EnergyUnits
end XuGap
