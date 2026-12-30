import Recon.Stmt.Free
import Recon.Proof.FreeTools

/-!
# The node `QbQ`: `Q̄⁰_-` and `Q⁰_α` anticommute to `∂_{α -}`, and `Q⁰_α` is odd
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- **The node `QbQ`.** -/
theorem qbQ : QbQ := fun α x => by
  refine ⟨eq_sub_of_add_eq ?_, par_Q α x⟩
  have h := (isDer_Qb 0).anti (isDer_Q α) (fun x => by rw [← par_eq]; exact par_Qb 0 x) (fun x => by rw [← par_eq]; exact par_Q α x)
  have e (p : Spin) : μb 0 * (μ α * p) = μ α * μb 0 * p := by ring
  have e' (p : Spin) : μ α * (μb 0 * p) = μ α * μb 0 * p := by ring
  exact der_ext h (isDer_Dd α) (by simp [e]) (by simp [e']) (by simp [e']) (by simp [e]) x

example : QbQ := qbQ

end Recon.Free

#print axioms Recon.Free.qbQ
