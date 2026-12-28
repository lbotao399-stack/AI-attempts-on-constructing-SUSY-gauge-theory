import BareBond

/-!
# One sequence of auxiliary gauge laws for both marked and empty words
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

inductive Chain : ℕ → ℕ → Type
  | stay (n : ℕ) : Chain n n
  | step {n m k : ℕ} : Chain n m → Bond m k → Chain n k

def Chain.out : {n m : ℕ} → Chain n m → (Config n → ℝ) → (Config m → ℝ)
  | _,_,.stay _,f => f
  | _,_,.step z w,f => w.out (Chain.out z f)

variable {a : Micro S} (z : Chain a.side S.n)

theorem chain_positive (t : Chain n m) (f : Config n → ℝ) (p : ∀ U, 0 ≤ f U) :
    ∀ V, 0 ≤ t.out f V := by
  induction t with
  | stay => rw [Chain.out]; exact p
  | step _ w ih => rw [Chain.out]; exact out_pos w ih

theorem chain_integral (t : Chain n m) (f : Config n → ℝ) (h : Measurable f)
    (i : Integrable f (linkMeasure n)) :
    Measurable (t.out f) ∧ Integrable (t.out f) (linkMeasure m) ∧
    (∫ V, t.out f V ∂linkMeasure m) = ∫ U, f U ∂linkMeasure n := by
  induction t with
  | stay => rw [Chain.out]; exact ⟨h,i,rfl⟩
  | step _ w ih =>
    rw [Chain.out]
    obtain ⟨q,b,d⟩ := ih
    exact ⟨out_meas w q,out_integrable w q b,(out_mass w q b).trans d⟩

def atTerminal (z : Chain a.side S.n) (y : Column a) (V : Config S.n) :=
  Real.exp (-a.u) * z.out y.density V

theorem terminal_sign (y : Column a) (V : Config S.n) : 0 ≤ atTerminal z y V :=
  mul_nonneg (Real.exp_pos _).le (chain_positive z _ (density_nonneg y) V)

theorem terminal_integrable (y : Column a) :
    Integrable (atTerminal z y) (linkMeasure S.n) :=
  (chain_integral z _ (density_meas y) (density_integrable y)).2.1.const_mul (Real.exp (-a.u))

theorem terminal_original (y : Column a) :
    (∫ V, atTerminal z y V ∂linkMeasure S.n) = y.compensated := by
  unfold atTerminal
  rw [integral_const_mul,(chain_integral z _ (density_meas y) (density_integrable y)).2.2]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.chain_positive
#print axioms XuGap.MagneticGrid.chain_integral
#print axioms XuGap.MagneticGrid.terminal_sign
#print axioms XuGap.MagneticGrid.terminal_integrable
#print axioms XuGap.MagneticGrid.terminal_original
