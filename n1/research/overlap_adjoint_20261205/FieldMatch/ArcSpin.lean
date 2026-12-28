import ArcIntegral
import SpinRows

/-!
# One first primitive for all dotted spinors

Linearity is proved before applying the null translation. Neither a
unit frame nor a choice of the curl primitive is used for this part.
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

theorem form_combination {f g h : Momentum → Op H} (a b : ℂ)
    (eq : ∀ w, f w = a • g w - b • h w) (y : FourMomentum) :
    displacement_form f y = a • displacement_form g y - b • displacement_form h y := by
  simp only [displacement_form,samples_apply,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm a (jointVector y j),smul_comm b (jointVector y j),← smul_sub]
  congr 1
  simp only [euclidean_velocity,eq,smul_sub]
  module

theorem component_combination (z w : Z) (a b : ℂ) :
    components (a • z - b • w) = a • components z - b • components w := by
  funext j
  by_cases h : j = 0 <;> simp [components,h]

variable {V τ : Type} [AddCommGroup V] [Module ℂ V] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    (C : MultipletChart Z₀ F) (φ : V) (d : ℝ) (k : SphereArc) (t : ℝ)

theorem N_combination {x : FourMomentum} (hx : x.1 ≠ 0) (z w : Z) (a b : ℂ) (y : Momentum) :
    site_N F (sep_order C x d) φ (components (bar (a • z - b • w))) y =
      a • site_N F (sep_order C x d) φ (components (bar z)) y -
        b • site_N F (sep_order C x d) φ (components (bar w)) y := by
  simp only [site_N,columns_bar,component_combination,map_sub,map_smul,
    sep_left C _ _ _ _ _ hx,sep_right C _ _ _ _ _ hx,smul_sub]
  abel

theorem N_integral_combination (z w : Z) (a b : ℂ) :
    (∫ s in (0:ℝ)..1, arc_N C φ (components (bar (a • z - b • w))) d k t s) =
      a • (∫ s in (0:ℝ)..1, arc_N C φ (components (bar z)) d k t s) -
        b • (∫ s in (0:ℝ)..1, arc_N C φ (components (bar w)) d k t s) := by
  have e : IntervalIntegrable (fun s => a • arc_N C φ (components (bar z)) d k t s)
      volume 0 1 := (N_integrable C k t φ (components (bar z)) d).smul a
  have f : IntervalIntegrable (fun s => b • arc_N C φ (components (bar w)) d k t s)
      volume 0 1 := (N_integrable C k t φ (components (bar w)) d).smul b
  rw [← intervalIntegral.integral_smul,← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_sub e f]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s hs
  exact form_combination a b (N_combination C φ d (k.positive t hs).ne' z w a b)
    (k.velocity t s)

def arc_first : Z →ₗ[ℂ] Op H where
  toFun z := ∫ s in (0:ℝ)..1, arc_N C φ (components (bar z)) d k t s
  map_add' z w := by simpa using N_integral_combination C φ d k t z w 1 (-1)
  map_smul' a z := by simpa using N_integral_combination C φ d k t z z a 0

#print axioms XuGap.EnergyUnits.form_combination
#print axioms XuGap.EnergyUnits.component_combination
#print axioms XuGap.EnergyUnits.N_combination
#print axioms XuGap.EnergyUnits.N_integral_combination
end EnergyUnits
end XuGap
