import KernelJets.Physical

/-! Use both orientations of M and N on the actual carry. This bounds the signed defect without discarding either negative term. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {u : E} {D P L T : ℝ}
open ActualSixPhysicalRows851 ActualEnergyOccurrence851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    {U : E → Rows F B C K}
variable (r : Physical N u D P T U)

include r in
theorem defect_read (i : CC C) :
    priced N u (D+(D+D)) (P*T+P*(P*(P*T))+P*(P*(P*T)))
      (fun w => (defectMatrix (U w) *ᵥ carry (U w)) i) := by
  have p := zero_le_one.trans r.size
  have t := zero_le_one.trans r.position
  have d := r.rate
  have m := read_matrix r.M.backward (f := fun w => pull (U w)) r.pull d
    (add_nonneg d d) (by positivity) i
  have n := read_matrix r.N₀.backward (f := fun w => compl (U w)) r.complement d
    (add_nonneg d d) (by positivity) i
  simp only [defectMatrix,sub_mulVec,one_mulVec,← mulVec_mulVec,Pi.sub_apply]
  exact minus (minus (upgrade (r.carry i) d (le_add_of_nonneg_right (add_nonneg d d))) m) n

omit [DecidableEq C] in
include r in
theorem mismatch_read (i : CC C) :
    priced N u (D+D) (P*(P*T)+P*T)
      (fun w => ((U w).Mᵀ *ᵥ eAll (U w)) i - (U w).coarse i) :=
  minus (r.back i) (upgrade (r.coarse i) r.rate (le_add_of_nonneg_right r.rate))

theorem pairs (f : Fin 2 → Fin 3 → E → ℝ) (q : ∀ i j, priced N u D P (f i j)) :
    priced N u D (6*P) (fun w => ∑ i, ∑ j, f i j w) := by
  have a := uniform_sum (fun i w => ∑ j, f i j w) (fun i => uniform_sum (f i) (q i))
  simp only [Fintype.card_fin,Nat.cast_ofNat] at a
  convert! a using 1
  ring

theorem triples (f : Fin 3 → E → ℝ) (q : ∀ i, priced N u D P (f i)) :
    priced N u D (3*P) (fun w => ∑ i, f i w) := by
  simpa using uniform_sum f q

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.defect_read
#print axioms XuGap.KernelJets.mismatch_read
#print axioms XuGap.KernelJets.pairs
#print axioms XuGap.KernelJets.triples
