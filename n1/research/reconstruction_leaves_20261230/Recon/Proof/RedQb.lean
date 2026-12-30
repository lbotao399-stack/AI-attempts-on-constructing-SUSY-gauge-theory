import Recon.Stmt.Free
import Recon.Proof.FreeTools

/-!
# The node `RedQb`: `red` is a projection that annihilates variations and has closed values
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

theorem red_red (x) : red (red x) = red x :=
  alg_ext (φ := red.comp red) (ψ := red) (by simp [r0_r0]) (by simp) (by simp) (by simp [r0_r0]) x

theorem red_Qb0 (x) : red (Qb 0 x) = 0 := by
  have := der_comp (isDer_Qb 0) (isDer_Qb 0) (sub_sg (-1) _ _) (φ := red) 0 (by simp) (by simp) (by simp) (by simp) x
  rwa [zero_smul] at this

theorem Qb0_red (x) : Qb 0 (red x) = 0 := by
  refine alg_ind (C := fun x => Qb 0 (red x) = 0) (fun r => ?_) (by simp) (by simp) (by simp) (by simp) (fun x y hx hy => ?_) (fun x y hx hy => ?_) x
  · beta_reduce; rw [AlgHom.commutes, (isDer_Qb 0).c]
  · beta_reduce at *; rw [map_mul, Qb_mul, hx, hy, mul_zero, zero_mul, add_zero]
  · beta_reduce at *; rw [map_add, map_add, hx, hy, add_zero]

/-- **The node `RedQb`.** -/
theorem redQb : RedQb := fun x => ⟨red_Qb0 x, Qb0_red x, red_red x⟩

example : RedQb := redQb

end Recon.Free

#print axioms Recon.Free.redQb
