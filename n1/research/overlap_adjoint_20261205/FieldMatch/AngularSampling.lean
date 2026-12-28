import AngularModes
import XuGap.AngularLift

/-!
# Finite interpolation on the mean-zero coefficient space

Use the same linear choice of finitely supported arc weights for
the endpoint difference and both primitives, before choosing a
spinor, a band, a radius or a spectator. The identity between two
copies of the coefficient space records the exact right inverse.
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


variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℂ A] (D : SphereModes A)

theorem SphereModes.section_exists :
    ∃ s : A →ₗ[ℂ] (SphereArc →₀ ℂ),
      (Finsupp.linearCombination ℂ D.difference).comp s = LinearMap.id := by
  apply LinearMap.exists_rightInverse_of_surjective
  apply LinearMap.range_eq_top.mpr
  exact fun x => D.represent x

def SphereModes.weights : A →ₗ[ℂ] (SphereArc →₀ ℂ) := D.section_exists.choose

theorem SphereModes.recovery (x : A) :
    (∑ a ∈ (D.weights x).support, D.weights x a • D.difference a) = x :=
  LinearMap.ext_iff.mp D.section_exists.choose_spec x

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

def SphereModes.sample (f : SphereArc → Y) : A →ₗ[ℂ] Y :=
  (Finsupp.linearCombination ℂ f).comp D.weights

theorem SphereModes.sample_apply (f : SphereArc → Y) (x : A) :
    D.sample f x = ∑ a ∈ (D.weights x).support, D.weights x a • f a := rfl

theorem SphereModes.sample_linear (L : A →ₗ[ℂ] Y) (x : A) :
    D.sample (fun a => L (D.ev (a.w 1)) - L (D.ev (a.w 0))) x = L x := by
  rw [D.sample_apply]
  have h := congrArg L (D.recovery x)
  simpa only [map_sum,map_smul,SphereModes.difference,map_sub] using h

def SphereModes.expansion : AngularExpansion Momentum A A where
  μ := direction_law
  prob := direction_prob
  ev := D.ev
  int := D.integrable
  zero := D.zero
  d := LinearMap.id
  arc := by
    intro u w
    refine ⟨fun t : ℝ => D.ev u + t • (D.ev w - D.ev u),
      fun _ => D.ev w - D.ev u,by simp,by simp,?_⟩
    intro t
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const
      (D.ev w - D.ev u)).const_add (D.ev u))

theorem SphereModes.expansion_lift (w : Momentum) :
    D.expansion.lift w = D.ev w := D.expansion.evaluation w

#print axioms XuGap.EnergyUnits.SphereModes.section_exists
#print axioms XuGap.EnergyUnits.SphereModes.recovery
#print axioms XuGap.EnergyUnits.SphereModes.sample_apply
#print axioms XuGap.EnergyUnits.SphereModes.sample_linear
#print axioms XuGap.EnergyUnits.SphereModes.expansion_lift
end EnergyUnits
end XuGap
