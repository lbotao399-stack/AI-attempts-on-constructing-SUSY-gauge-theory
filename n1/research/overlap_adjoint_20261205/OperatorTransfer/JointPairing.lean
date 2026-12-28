import ChiralMeasure

/-!
# The physical spectral integral at two different vectors

Polarization is in the original physical measure. It agrees with
the operator pairing whenever the diagonal integrals are given by
a linear operator, without a self-adjointness requirement.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose
open scoped InnerProduct
variable {g : Generators m} {φ : Grading s} (q : Charges g φ)
    {x y : D} {a b : H} {A B : Ops D}

open Spectral
open scoped ENNReal
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
variable (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))


def jointPairing (m : Motion s) (y x : H) (f : Four → ℂ) : ℂ :=
  ((∫ p, f p ∂physicalMeasure m (y+x)) - (∫ p, f p ∂physicalMeasure m (y-x))
    - Complex.I * ((∫ p, f p ∂physicalMeasure m (y+Complex.I • x)) -
      (∫ p, f p ∂physicalMeasure m (y-Complex.I • x)))) / 4

omit [CompleteSpace H] in
theorem polarize_inner (a b c d : H) :
    (⟪a+b,c+d⟫_ℂ - ⟪a-b,c-d⟫_ℂ -
      Complex.I * (⟪a+Complex.I • b,c+Complex.I • d⟫_ℂ -
        ⟪a-Complex.I • b,c-Complex.I • d⟫_ℂ)) / 4 = ⟪a,d⟫_ℂ := by
  simp only [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
    inner_smul_left,inner_smul_right,Complex.conj_I]
  linear_combination (-⟪a,d⟫_ℂ/2 + ⟪b,c⟫_ℂ/2) * Complex.I_sq

theorem joint_operator (R : OpH) {f : Four → ℂ}
    (hr : ∀ v, ⟪v,R v⟫_ℂ = ∫ p, f p ∂physicalMeasure m v) (a b : H) :
    jointPairing m a b f = ⟪a,R b⟫_ℂ := by
  unfold jointPairing
  simp only [← hr,map_add,map_sub,map_smul]
  exact polarize_inner a b (R a) (R b)

include q in
theorem pairing_translation (u : Four) (a b : H) :
    jointPairing m a b (phase u) = ⟪a,m.U (-merge u) b⟫_ℂ :=
  joint_operator _ (fun v => ((physical_pvm g q.positive).1 v).2 u) a b

include unit mul strong motion in
theorem chiral_pairing (hx : x ∈ chiralCore q) (hy : ∀ i, q.physical.Q i y = 0)
    {f : Four → ℂ} (hf : ∀ v, Integrable f (physicalMeasure m v)) :
    jointPairing m y x f = f 0 * (⟪y,s.Ω⟫_ℂ * ⟪s.Ω,x⟫_ℂ) := by
  have ha := chiral_difference q T unit mul strong motion hx hy 1 hf
  simp only [one_smul] at ha
  unfold jointPairing
  rw [ha,chiral_difference q T unit mul strong motion hx hy Complex.I hf,
    ← chiral_factor q hx hy]
  change _ = f 0 * ⟪(y:H),(x:H)⟫_ℂ
  conv_rhs => rw [← polarize_inner (y:H) (x:H) (y:H) (x:H)]
  ring

#print axioms XuGap.EnergyUnits.polarize_inner
#print axioms XuGap.EnergyUnits.joint_operator
#print axioms XuGap.EnergyUnits.pairing_translation
#print axioms XuGap.EnergyUnits.chiral_pairing
end EnergyUnits
end XuGap
