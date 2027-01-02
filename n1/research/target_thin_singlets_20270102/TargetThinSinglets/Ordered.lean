import TargetThinSinglets.SameGrid

/-! Expansion of one ordered power. Products in the coefficient field commute. The products in the exterior algebra retain their input order. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem expand {A I : Type*} [Ring A] [Algebra ℂ A] [Fintype I]
    (w : I → ℂ) (a : I → A) (j : ℕ) :
    (∑ i, w i • a i)^j = ∑ v : Fin j → I,
      (∏ i, w (v i)) • (List.ofFn fun i => a (v i)).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => I)),
      Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    change (w i • a i) * ((∏ k, w (v k)) • (List.ofFn fun k => a (v k)).prod) =
      (∏ k, w (Fin.cons (α := fun _ : Fin (j+1) => I) i v k)) • (List.ofFn fun k => a (Fin.cons (α := fun _ : Fin (j+1) => I) i v k)).prod
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,List.ofFn_succ,
      List.prod_cons,smul_mul_assoc,mul_smul_comm,mul_smul]
    exact smul_comm _ _ _

end
end TargetThinSinglets

#print axioms TargetThinSinglets.expand
