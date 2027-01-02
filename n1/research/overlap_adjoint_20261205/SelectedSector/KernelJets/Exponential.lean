import KernelJets.Normalization
import KernelJets.Quadratic
import WickJets.Loss

/-! Normalize the exponential by its own value at the same center. At order k the loss has degree k in one plus the squared norm of the complete marginal. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}

def expRate (K : ℕ) (β : ℂ) (D B : ℝ) :=
  expense K Complex.exp 0 * (D*(1+‖-β/2‖*(B+B)))

theorem expRate_nn {β : ℂ} (hd : 0 ≤ D) (hb : 0 ≤ B) :
    0 ≤ expRate K β D B := by unfold expRate expense; positivity

theorem difference (β : ℂ) (f : E → ℝ) {T : ℝ} (ht : 1 ≤ T) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (h : priced K u D (B*T) f) :
    priced K u (expRate K β D B * T) 1
      (fun w => Complex.exp (-β*(f w:ℂ)/2 - -β*(f u:ℂ)/2)) := by
  let g := fun w => (f w : ℂ)
  have hp : 0 ≤ T := zero_le_one.trans ht
  have a : priced K u D (B*T) g := toComplex u h
  have b := a.sub (relax (constant K u (g u)) le_rfl hd (norm_nonneg _) a.value)
  have q := (constant K u (-β/2)).mul b
  rw [zero_add] at q
  have eq : (fun w => -β*(f w:ℂ)/2 - -β*(f u:ℂ)/2) = fun w => -β/2 * (g w - g u) := by
    funext w
    dsimp [g]
    ring
  simp_rw [show ∀ w, -β*(f w:ℂ)/2 - -β*(f u:ℂ)/2 = -β/2 * (g w - g u) from congrFun eq]
  let d := D*(1+‖-β/2‖*(B+B))*T
  have nn : 0 ≤ d := by unfold d; positivity
  have b' (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ K) :
      ‖iteratedFDeriv ℝ i (fun w => -β/2*(g w-g u)) u‖ ≤ d^i := by
    refine (q.2 i hk).trans ?_
    unfold d
    rw [mul_assoc,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd _)
    rw [← add_mul,← mul_assoc]
    exact (positive_power (by positivity) hi).trans (pow_le_pow_left₀ (by positivity)
      (by rw [add_mul,one_mul]; exact add_le_add_left ht _) i)
  rw [expRate,mul_assoc]
  exact exponential nn q.1 (by simp) b'

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.expRate
#print axioms XuGap.KernelJets.expRate_nn
#print axioms XuGap.KernelJets.difference
