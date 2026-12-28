import LocalBounds.AngularOrder
import LocalBounds.FrameRotate
/-! J has one undotted and one dotted index. The primitive B* has four
dotted indices. The two coefficient spaces use the same angular chart. -/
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




def Compose.currentTensor (M : PointMultiplet q.physical V τ) :
    BoostCover.Tensor 1 1 →ₗ[ℂ] V where
  toFun y := ∑ i, ∑ k, y k i • M.J i k
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.smul_sum,smul_smul]

theorem Compose.current_component (M : PointMultiplet q.physical V τ) (i k : Fin 2) :
    currentTensor M (BoostCover.unitTensor k i) = M.J i k := by
  fin_cases i <;> fin_cases k <;> simp [currentTensor,BoostCover.unitTensor]

theorem Compose.current_extreme (M : PointMultiplet q.physical V τ) (c : ℂ) :
    currentTensor M (BoostCover.extreme 1 1 c) =
      D1.mix (bar (1,c)) (D1.jz M (1,c)) := by
  simp [currentTensor,BoostCover.extreme,Fin.sum_univ_two,D1.mix,D1.jz,bar,smul_add,smul_smul]
  module

def Compose.fourDotted (z : UniformGradient.Z) : BoostCover.Tensor 4 0 :=
  fun i _ => z.1 ^ (4-i.val) * z.2 ^ i.val

theorem Compose.four_chart (c : ℂ) : fourDotted (1,c) = BoostCover.extreme 4 0 c := by
  funext i k
  have hk : k = 0 := by omega
  simp [fourDotted,BoostCover.extreme,hk]

def Compose.primitiveTensor (M : PointMultiplet q.physical V τ)
    (R : SU2 →* (V ≃ₗ[ℂ] V)) (encode : Hook.S → τ)
    (B : BoostCover.Tensor 4 0 →ₗ[ℂ] V) : Prop :=
  ∀ z, ∀ hz : det z (perp z) = 1, ∀ f : hookTests.compact,
    M.smear (encode f) false (R (spinTurn z hz) M.Bstar) =
      D1.tested M (encode f) (B (fourDotted z))

theorem Compose.primitive_from_rotations
    {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}
    (rot : ∀ r, R r M.Bstar = B (fourDotted (bar (spinColumn r 0))))
    (even : ∀ r, ∀ f : hookTests.compact, M.smear (encode f) true (R r M.Bstar) = 0) :
    primitiveTensor M R encode B := by
  intro z hz f
  have eq := rot (spinTurn z hz)
  rw [(turn_columns hz).1] at eq
  rw [←eq,D1.tested,even,add_zero]

#print axioms XuGap.Compose.current_component
#print axioms XuGap.Compose.current_extreme
#print axioms XuGap.Compose.four_chart
#print axioms XuGap.Compose.primitive_from_rotations
end XuGap
