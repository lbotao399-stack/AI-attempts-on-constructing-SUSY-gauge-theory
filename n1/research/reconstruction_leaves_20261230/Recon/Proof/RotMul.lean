import Recon.Stmt.FreeScalar
import Recon.Proof.FreeTools

/-!
# The node `RotMul`: the rotations are an action
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- `rotA g` substitutes with the inverse matrices, so the order is kept. -/
theorem rS_mul (g h : GoT.SL2 × GoT.SL2) (p : Spin) : rS (g * h) p = rS g (rS h p) := by
  have : rS (g * h) = (rS g).comp (rS h) := MvPolynomial.algHom_ext fun i => by
    rcases i with i | i
    · refine (rS_μ _ i).trans (Eq.trans ?_ (congrArg (rS g) (rS_μ h i)).symm)
      rw [Prod.fst_mul, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul]
      simp only [map_sum, map_smul, rS_μ, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    · refine (rS_μb _ i).trans (Eq.trans ?_ (congrArg (rS g) (rS_μb h i)).symm)
      rw [Prod.snd_mul, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul]
      simp only [map_sum, map_smul, rS_μb, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
  exact AlgHom.congr_fun this p

/-- **The node `RotMul`.** -/
theorem rotMul : RotMul := fun g h x =>
  alg_ext (φ := rotA (g * h)) (ψ := (rotA g).comp (rotA h)) (by simp [rS_mul]) (by simp [rS_mul]) (by simp [rS_mul]) (by simp [rS_mul]) x

example : RotMul := rotMul

end Recon.Free

#print axioms Recon.Free.rotMul
