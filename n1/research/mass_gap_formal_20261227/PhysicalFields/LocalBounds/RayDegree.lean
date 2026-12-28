import LocalBounds.VariationDegree
import LocalBounds.EvenProfile
/-! A derivative in the null direction is the mixed anticommutator
of the very same two spinor charges on V. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul




variable {α : Type} {n : Spatial} {j : ℝ} {T : SL2 → H ≃ₗᵢ[ℂ] H}

variable {a : V} {p : Bool}

theorem Compose.chiral_degrees
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (hz : direction z 0 = 1) (w : rayWeightLaw q T (rayAxis z) z)
    (hp : testParity M p a) (ha : a ∈ weightSpace s T (rayAxis z) read j) :
    leftCharge M z a ∈ weightSpace s T (rayAxis z) read (j+1/2) ∧
    D1.barz M z a ∈ weightSpace s T (rayAxis z) read (j+1/2) := by
  obtain ⟨h,k⟩ := ray_keeps q (axis_companion hz)
  refine ⟨variation_degree G same h k w.1 w.2 (test_left_action hp z) ha,?_⟩
  have u : keepsCut s (rayOp q z).dagger.dagger := by rw [Ops.involution]; exact h
  have v : actionWeight (fun n e => T (spinBoost n e)) (rayAxis z) (1/2)
      (rayOp q z).dagger.dagger.act := by rw [Ops.involution]; exact w.1
  exact variation_degree G same k u w.2 v (test_bar_action hp z) ha

def Compose.lightDerivative (M : PointMultiplet q.physical V τ) (z : Z) :=
  D1.mix (bar z) (D1.pz M z)

theorem Compose.light_mixed (M : PointMultiplet q.physical V τ) (z : Z) (a : V) :
    D1.barz M z (leftCharge M z a) + leftCharge M z (D1.barz M z a) =
      (2:ℂ) • lightDerivative M z a := by
  have h (i k : Fin 2) : M.bar k (M.Q i a) =
      (2:ℂ) • M.deriv i k a - M.Q i (M.bar k a) := eq_sub_of_add_eq (M.mixed i k a)
  simp only [D1.barz,leftCharge,lightDerivative,D1.mix,D1.pz,bar,LinearMap.add_apply,
    LinearMap.smul_apply,map_smul,map_add,h]
  module

theorem Compose.light_degree
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (hz : direction z 0 = 1) (w : rayWeightLaw q T (rayAxis z) z)
    (hp : testParity M p a) (ha : a ∈ weightSpace s T (rayAxis z) read j) :
    lightDerivative M z a ∈ weightSpace s T (rayAxis z) read (j+1) := by
  obtain ⟨l,r⟩ := chiral_degrees G same hz w hp ha
  have h := (chiral_degrees G same hz w (test_left_parity hp z) l).2
  have k := (chiral_degrees G same hz w (test_bar_parity hp z) r).1
  have u := Submodule.add_mem _ h k
  rw [light_mixed,show j+1/2+1/2 = j+1 by ring] at u
  exact (Submodule.smul_mem_iff _ (by norm_num : (2:ℂ) ≠ 0)).mp u

#print axioms XuGap.Compose.chiral_degrees
#print axioms XuGap.Compose.light_mixed
#print axioms XuGap.Compose.light_degree
end XuGap
