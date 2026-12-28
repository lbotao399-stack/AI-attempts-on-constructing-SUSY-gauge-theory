import LocalBounds.OddAction
import LocalBounds.DerivativeOrder
/-! The mixed primitive is the sum of a physical odd variation and a
translation derivative of the current, with the FZ scalar factor. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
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



def Compose.testLinear (M : PointMultiplet q.physical V τ) (f : τ) :
    V →ₗ[ℂ] Module.End ℂ D := M.smear f false + M.smear f true

theorem Compose.test_odd_charge (M : PointMultiplet q.physical V τ) (f : τ) (z : Z) (i : Fin 2) :
    testLinear M f (M.Q i (diag (odd M) z)) =
      q.physical.undotted i true (nullField (M.fz f) z) := by
  rw [← null_tested M f z]
  simp only [testLinear,LinearMap.add_apply,D1.tested,M.hQ,Bool.not_false,Bool.not_true,
    null_odd M z f,map_zero,zero_add,add_zero]

def Compose.currentDerivative (M : PointMultiplet q.physical V τ) (z : Z) (i : Fin 2) :=
  D1.mix (bar z) (D1.pz M z) (D1.jz M z i)

theorem Compose.test_current_derivative (M : PointMultiplet q.physical V τ)
    (f : τ) (z : Z) (i : Fin 2) :
    testLinear M f (currentDerivative M z i) =
      nullDerivative q.physical z (spinCurrent (M.fz f) i z) := by
  simp [currentDerivative,testLinear,D1.mix,D1.pz,D1.jz,bar,
    nullDerivative,spinCurrent,spinDerivative,M.hd,M.hJ]

def Compose.mixedVector (M : PointMultiplet q.physical V τ) (z : Z) (i : Fin 2) :=
  (1/2:ℂ) • M.Q i (diag (odd M) z) - (-1 / (2*M.cX)) • currentDerivative M z i

theorem Compose.test_mixed (M : PointMultiplet q.physical V τ) (f : τ) (z : Z) (i : Fin 2) :
    testLinear M f (mixedVector M z i) = mixedField (M.fz f) z i := by
  rw [mixedVector,map_sub,map_smul,map_smul,test_odd_charge,test_current_derivative,
    mixedField,FZ.c₁,M.common]

theorem Compose.mixed_order
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (hJ : ∀ i k, M.J i k ∈ powerSpace read 2)
    (ha : diag (odd M) z ∈ powerSpace read (5/2)) (i : Fin 2) :
    mixedVector M z i ∈ powerSpace read 3 := by
  let B := powerSpace read 3
  have hq : M.Q i (diag (odd M) z) ∈ B := by
    have k := odd_action_order G same (null_odd M z) ha i
    rwa [show (5/2:ℝ) + 1/2 = 3 by norm_num] at k
  have hj : D1.jz M z i ∈ powerSpace read 2 :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (hJ i 0)) (Submodule.smul_mem _ _ (hJ i 1))
  have hd (a k : Fin 2) : M.deriv a k (D1.jz M z i) ∈ B := by
    have h := spin_derivative_order G same hj a k
    rwa [show (2:ℝ) + 1 = 3 by norm_num] at h
  have hu (a : Fin 2) : D1.pz M z a (D1.jz M z i) ∈ B :=
    B.add_mem (B.smul_mem _ (hd a 0)) (B.smul_mem _ (hd a 1))
  have h : currentDerivative M z i ∈ B :=
    B.add_mem (B.smul_mem _ (hu 0)) (B.smul_mem _ (hu 1))
  exact B.sub_mem (B.smul_mem _ hq) (B.smul_mem _ h)

#print axioms XuGap.Compose.test_odd_charge
#print axioms XuGap.Compose.test_current_derivative
#print axioms XuGap.Compose.test_mixed
#print axioms XuGap.Compose.mixed_order
end XuGap
