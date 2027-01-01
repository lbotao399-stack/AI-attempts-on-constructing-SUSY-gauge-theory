import ProtectedIntegral.Exponential

/-! Actual protected factors for a bounded test or a bounded term in the exponent, with separate rates and no constant price for each undifferentiated protector. -/
namespace XuGap.ProtectedIntegral
noncomputable section
open scoped BigOperators

open FrozenLog (square square_scale)
open InteriorJets (fixed fixed_smooth)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {c d t D B : ℝ} {v : Fin 3 → ℝ} {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {f : E → Fin 3 → ℝ} {F : E → ℂ}

inductive Form
  | direct
  | exponent

def apply (m : Form) (z w : ℂ) :=
  match m with
  | .direct => z*w
  | .exponent => Complex.exp (-z*w) - 1

def amplitude (m : Form) (z : ℂ) :=
  match m with
  | .direct => ‖z‖
  | .exponent => ‖z‖*Real.exp ‖z‖

def speed (m : Form) (N : ℕ) (D B : ℝ) :=
  match m with
  | .direct => D
  | .exponent => KernelJets.expense N Complex.exp 0 * D * (1+B)

theorem apply_zero (m : Form) (z : ℂ) : apply m z 0 = 0 ∧ apply m 0 z = 0 := by
  cases m <;> simp [apply]

theorem amplitude_nn (m : Form) (z : ℂ) : 0 ≤ amplitude m z := by
  cases m <;> simp only [amplitude] <;> positivity

theorem speed_nn (m : Form) (N : ℕ) (hd : 0 ≤ D) (hb : 0 ≤ B) :
    0 ≤ speed m N D B := by
  cases m <;> simp only [speed,KernelJets.expense] <;> positivity

theorem factor (m : Form) (z : ℂ) (hd : 0 ≤ D) (b : m = .exponent → ‖z‖ ≤ B)
    (p : priced N u D 1 F) :
    priced N u (speed m N D B) (amplitude m z) (fun w => apply m z (F w)) := by
  cases m with
  | direct => simpa only [apply,speed,amplitude,zero_add,mul_one] using
      (WickJets.constant N u z).mul p
  | exponent => exact exponential hd (b rfl) p

theorem measured {Ω : Type} [MeasurableSpace Ω] (m : Form) {z w : Ω → ℂ}
    (mz : Measurable z) (mw : Measurable w) :
    Measurable (fun y => apply m (z y) (w y)) := by
  cases m with
  | direct => exact mz.mul mw
  | exponent =>
    exact (Complex.continuous_exp.measurable.comp (mz.neg.mul mw)).sub measurable_const

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.Form
#print axioms XuGap.ProtectedIntegral.apply
#print axioms XuGap.ProtectedIntegral.amplitude
#print axioms XuGap.ProtectedIntegral.speed
#print axioms XuGap.ProtectedIntegral.apply_zero
#print axioms XuGap.ProtectedIntegral.amplitude_nn
#print axioms XuGap.ProtectedIntegral.speed_nn
#print axioms XuGap.ProtectedIntegral.factor
#print axioms XuGap.ProtectedIntegral.measured
