import WindowLog.Continuity

/-! Absolute convergence on the positive half-line justifies interchanging the resolvent series with integration at every starting coordinate. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}
open Set
open WindowJets (factor factor_pos factor_le)
variable {B : ℝ}
variable (p : A.PosDef) (h : Bound A O M B q)

include h p in
theorem integrated (i : G) (n : ℕ) :
    IntegrableOn (term A O i n) (Ioi 0) ∧
    (∫ u in Ioi 0, ‖term A O i n u‖) ≤ B*q^(n+1)*M := by
  have d : ∀ᵐ u ∂volume.restrict (Ioi 0),
      ‖term A O i n u‖ ≤ B*q^(n+1)*factor M u ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact majorant h i n (le_of_lt hu)
  have z := (square h.upper).1.const_mul (B*q^(n+1))
  have k := z.mono' ((term_cont p O i n).aestronglyMeasurable measurableSet_Ioi) d
  refine ⟨k,(integral_mono_ae k.norm z d).trans_eq ?_⟩
  rw [integral_const_mul,(square h.upper).2]

include h p in
theorem absolute (i : G) : Summable (fun n => ∫ u in Ioi 0, ‖term A O i n u‖) := by
  have a : Summable (fun n : ℕ => q^(n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h.nonneg h.small)
  exact ((a.mul_left B).mul_right M).of_nonneg_of_le (fun n =>
    integral_nonneg fun _ => norm_nonneg _) (fun n => (integrated p h i n).2)

include h p in
theorem entry_sum (i : G) :
    HasSum (fun n => ∫ u in Ioi 0, term A O i n u)
      (localLog p O i - reading p.1 Real.log i i) := by
  have k : Summable (fun n => ∫ u in Ioi 0, term A O i n u) :=
    Summable.of_norm_bounded (absolute p h i) (fun _ => norm_integral_le_integral_norm _)
  have b : ∀ n, Integrable (term A O i n) (volume.restrict (Ioi 0)) :=
    fun n => (integrated p h i n).1
  refine k.hasSum_iff.mpr ?_
  rw [integral_tsum_of_summable_integral_norm b (absolute p h i),← (local_integral p O i).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (pointwise h i (le_of_lt hu)).tsum_eq

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.integrated
#print axioms XuGap.WindowLog.absolute
#print axioms XuGap.WindowLog.entry_sum
