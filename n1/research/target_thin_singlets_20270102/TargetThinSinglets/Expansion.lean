import TargetThinSinglets.Ordered

/-! Slot-dependent expansion for lists in a noncommutative algebra. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem product_sum {A I : Type*} [Ring A] [Algebra ℂ A] [Fintype I]
    {j : ℕ} (w : Fin j → I → ℂ) (a : Fin j → I → A) :
    (List.ofFn fun k => ∑ i, w k i • a k i).prod =
      ∑ v : Fin j → I, (∏ k, w k (v k)) • (List.ofFn fun k => a k (v k)).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ,List.prod_cons,
      ih (fun k => w k.succ) (fun k => a k.succ),
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => I)),
      Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    change (w 0 i • a 0 i) *
      ((∏ k, w k.succ (v k)) • (List.ofFn fun k => a k.succ (v k)).prod) =
      (∏ k, w k (Fin.cons (α := fun _ : Fin (j+1) => I) i v k)) •
        (List.ofFn fun k => a k (Fin.cons (α := fun _ : Fin (j+1) => I) i v k)).prod
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,List.ofFn_succ,
      List.prod_cons,smul_mul_assoc,mul_smul_comm,mul_smul]
    exact smul_comm _ _ _

end
end TargetThinSinglets

#print axioms TargetThinSinglets.product_sum
