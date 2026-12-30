import XuGap.FieldShell
import XuGap.ShellTransform

/-!
# The derivative of a high-spin point term
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {S a b c d : ℝ} {A B : ℝ → ℝ → H →L[ℂ] H}

variable [CompleteSpace H] {χ : CompactTransfer} {v : Momentum}
    {R j K : ℝ} {F G : ℝ → Momentum → H →L[ℂ] H}

def CompactTransfer.directional (χ : CompactTransfer) (v : Momentum) : CompactTransfer where
  f k := χ.f k * (⟪k,v⟫_ℝ : ℂ)
  smooth := χ.smooth.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const))
  compact := χ.compact.mul_right

theorem CompactTransfer.directional_apply (χ : CompactTransfer) (v k : Momentum) :
    χ.test k * (⟪k,v⟫_ℝ : ℂ) = (χ.directional v).test k := rfl

theorem TransferPatch.directional (p : TransferPatch χ v R) (k : Momentum)
    (hk : (χ.directional v).test k ≠ 0) : ‖k‖ ≤ R := by
  rw [← CompactTransfer.directional_apply] at hk
  exact p.bdd k (left_ne_zero_of_mul hk)

theorem OddShellFamily.high (p : TransferPatch χ v R)
    (u : OddShellFamily P Ω j K F) (hj : 3/2 ≤ j)
    (reg : ∀ E, 0 < E → E ≤ 1 → RegularBand (G E))
    (df : ∀ E, 0 < E → E ≤ 1 → ∀ x, HasLineDerivAt ℝ (F E) (G E x) x v) (S : ℝ) :
    ShellEstimate P Ω S (7/2) (5/2) (fun E s => shellRead χ.test (s*E) (G E)) := by
  have h := (u.shell p.pos p.directional S).derivative
  refine (h.weaken (c := 7/2) (d := 5/2) (by linarith) (by norm_num)).congr ?_
  intro E he hu s hs _
  exact (shell_derivative_eq (u.regular E he hu) (reg E he hu) (df E he hu)
    (mul_pos hs he) (χ.directional_apply v)).symm

end XuGap
