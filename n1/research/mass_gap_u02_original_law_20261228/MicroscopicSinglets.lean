import XuGap.CloverRows
import XuGap.MixedRows

/-!
# Actual microscopic mixed gauge singlets

Each ordered row may use its own clover label and base site. The
result is exact on singular configurations as well as regular ones.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01

variable {k : ℕ} (r : ActualU1FiniteRegulator)

inductive CloverLabel (n : ℕ)
  | current (x : Site n) (μ α : Fin 4)
  | traceRow (x : Site n) (α : Fin 4)

def cloverTest (U : r.gaugeConfig) : CloverLabel r.geometry.n → r.slots → ℂ
  | .current x μ α => supercurrentRow U x μ α
  | .traceRow x α => curvatureTraceRow U x α

def originalCloverRows (L : Fin k → CloverLabel r.geometry.n)
    (U : r.gaugeConfig) : Matrix (Fin k) r.slots ℂ :=
  Matrix.of fun i => cloverTest r U (L i)

theorem originalCloverRows_represented (L : Fin k → CloverLabel r.geometry.n) :
    onOriginal r (originalCloverRows r L) := by
  apply onOriginal_rows
  intro i
  change onOriginal r (fun U => cloverTest r U (L i))
  cases L i with
  | current x μ α => exact onOriginal_current r x μ α
  | traceRow x α => exact onOriginal_trace r x α

theorem originalCloverRows_covariant (L : Fin k → CloverLabel r.geometry.n)
    (G : Site r.geometry.n → SU2) (U : r.gaugeConfig) :
    originalCloverRows r L (originalChange G U) =
      originalCloverRows r L U * (originalRotation G)ᵀ := by
  ext i a
  change cloverTest r (originalChange G U) (L i) a =
    (cloverTest r U (L i) ᵥ* (originalRotation G)ᵀ) a
  rw [vecMul_transpose]
  cases L i <;> simp only [cloverTest,originalChange_current,originalChange_trace]

theorem originalCloverRows_invariant (L : Fin k → CloverLabel r.geometry.n)
    (G : Site r.geometry.n → SU2) (U : r.gaugeConfig) :
    originalProduct r (originalChange G U) (originalCloverRows r L (originalChange G U)) =
      originalProduct r U (originalCloverRows r L U) := by
  rw [originalCloverRows_covariant,originalProduct_covariant]

end XuGap

#print axioms XuGap.originalCloverRows_represented
#print axioms XuGap.originalCloverRows_covariant
#print axioms XuGap.originalCloverRows_invariant
