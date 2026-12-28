import LocalBounds.AxisWhole
import LocalBounds.OddAction
/-! Both chiral variations of any homogeneous D1 vector, prior to cutting. -/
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

def Compose.testParity (M : PointMultiplet q.physical V τ) (p : Bool) (a : V) : Prop :=
  ∀ f, M.smear f (!p) a = 0

def Compose.leftCharge (M : PointMultiplet q.physical V τ) (z : Z) : Module.End ℂ V :=
  D1.mix (bar z) M.Q

theorem Compose.test_bar_parity (h : testParity M p a) (z : Z) :
    testParity M (!p) (D1.barz M z a) := by
  intro f
  simp only [D1.barz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    M.hbar,Bool.not_not,h f,map_zero,smul_zero,add_zero]

theorem Compose.test_left_parity (h : testParity M p a) (z : Z) :
    testParity M (!p) (leftCharge M z a) := by
  intro f
  simp only [leftCharge,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    M.hQ,Bool.not_not,h f,map_zero,smul_zero,add_zero]

theorem Compose.test_bar_action (h : testParity M p a) (z : Z) (f : τ) :
    D1.tested M f (D1.barz M z a) =
      rotatedAction (rayOp q z).dagger.act p (D1.tested M f a) := by
  rw [ray_dagger,← spin_charge]
  have hk := h f
  cases p <;> simp only [Bool.not_true,Bool.not_false] at hk <;>
    simp [D1.tested,D1.barz,D1.mix,M.hbar,spinVariation,hk]

theorem Compose.test_left_action (h : testParity M p a) (z : Z) (f : τ) :
    D1.tested M f (leftCharge M z a) =
      rotatedAction (rayOp q z).act p (D1.tested M f a) := by
  have hk := h f
  change _ = rotatedAction (undottedCharge q.physical z) p _
  cases p <;> simp only [Bool.not_true,Bool.not_false] at hk <;>
    simp [D1.tested,leftCharge,D1.mix,bar,M.hQ,undottedCharge,Superalgebra.undotted,
      rotatedAction,gradedAction_even,gradedAction_odd,add_mul,mul_add,smul_mul_assoc,
      mul_smul_comm,hk] <;> module

#print axioms XuGap.Compose.test_bar_parity
#print axioms XuGap.Compose.test_left_parity
#print axioms XuGap.Compose.test_bar_action
#print axioms XuGap.Compose.test_left_action
end XuGap
