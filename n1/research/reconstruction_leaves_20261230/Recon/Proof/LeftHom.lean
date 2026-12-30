import Recon.Stmt.FreeScalar
import Recon.Proof.FreeTools

/-!
# The node `LeftHom`: the homotopy and `Q̄⁰_-` commute with the left rotations
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

theorem r0_rS_left (A) (p : Spin) : r0 (rS (A, 1) p) = rS (A, 1) (r0 p) := by
  have : r0.comp (rS (A, 1)) = (rS (A, 1)).comp r0 := MvPolynomial.algHom_ext fun i => by
    rcases i with i | i
    · refine (congrArg r0 (rS_μ (A, 1) i)).trans (Eq.trans ?_ (congrArg (rS (A, 1)) (r0_μ i)).symm)
      rw [rS_μ, map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, r0_μ]
    · refine (congrArg r0 (rS_μb_left A i)).trans ?_
      fin_cases i
      · exact r0_μb0.trans ((congrArg (rS (A, 1)) r0_μb0).trans (map_zero _)).symm
      · exact r0_μb1.trans ((congrArg (rS (A, 1)) r0_μb1).trans (rS_μb_left A 1)).symm
  exact AlgHom.congr_fun this p

theorem div_rS_left (A) (p : Spin) : div (rS (A, 1) p) = rS (A, 1) (div p) := by
  conv_lhs => rw [← sub_add_cancel p (r0 p), ← mul_div, map_add, map_mul, rS_μb_left, map_add, div_mul, ← r0_rS_left, div_r0, add_zero]

/-- **The node `LeftHom`.** -/
theorem leftHom : LeftHom := fun A x => by
  have a := der_comp isDer_hom isDer_hom (sub_sg (-1) _ _) (φ := rotA (A, 1)) 1 (by simp [div_rS_left]) (by simp) (by simp) (by simp [div_rS_left]) x
  have b := der_comp (isDer_Qb 0) (isDer_Qb 0) (sub_sg (-1) _ _) (φ := rotA (A, 1)) 1 (by simp) (by simp [-rS_μb, rS_μb_left])
    (by simp [-rS_μb, rS_μb_left]) (by simp) x
  rw [one_smul] at a b
  exact ⟨a.symm, b.symm⟩

example : LeftHom := leftHom

end Recon.Free

#print axioms Recon.Free.leftHom
