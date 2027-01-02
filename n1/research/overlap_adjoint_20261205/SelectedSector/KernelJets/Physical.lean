import KernelJets.MatrixPrice
import OriginalActualEnergyOccurrence851

/-! Physical inputs to the six-row calculation. No estimate on an assembled energy, defect or full owner is part of these data. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {u : E} {D P L T : ℝ}
open ActualSixPhysicalRows851 ActualEnergyOccurrence851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {U : E → Rows F B C K}

structure Physical (N : ℕ) (u : E) (D P T : ℝ) (U : E → Rows F B C K) : Prop where
  rate : 0 ≤ D
  size : 1 ≤ P
  position : 1 ≤ T
  fine : ∀ i, priced N u D (P*T) (fun w => (U w).fine i)
  noise : ∀ i, priced N u D (P*T) (fun w => (U w).noise i)
  coarse : ∀ i, priced N u D (P*T) (fun w => (U w).coarse i)
  carry : ∀ i, priced N u D (P*T) (fun w => ActualSixPhysicalRows851.carry (U w) i)
  first : ∀ i, priced N u D (P*T^2) (fun w => fineBase (U w) i)
  second : ∀ i, priced N u D (P*T^2) (fun w => noiseBase (U w) i)
  third : ∀ i, priced N u D (P*T^2) (fun w => coarseBase (U w) i)
  M : Both N u D P (fun w => (U w).M)
  N₀ : Both N u D P (fun w => (U w).N)

variable (r : Physical N u D P T U)

include r in
theorem Physical.all (i : InputRow F B) :
    priced N u D (P*T) (fun w => eAll (U w) i) := by
  rcases i with i|i
  · exact r.fine i
  · exact r.noise i

include r in
theorem Physical.pull (i : InputRow F B) :
    priced N u (D+D) (P*(P*T)) (fun w => ActualSixPhysicalRows851.pull (U w) i) := by
  have p := zero_le_one.trans r.size
  have t := zero_le_one.trans r.position
  exact read_matrix r.M.forward (f := fun w => ActualSixPhysicalRows851.carry (U w)) r.carry r.rate r.rate
    (by positivity) i

include r in
theorem Physical.complement (i : K) :
    priced N u (D+D) (P*(P*T)) (fun w => compl (U w) i) := by
  have p := zero_le_one.trans r.size
  have t := zero_le_one.trans r.position
  exact read_matrix r.N₀.forward (f := fun w => ActualSixPhysicalRows851.carry (U w)) r.carry r.rate r.rate
    (by positivity) i

include r in
theorem Physical.back (i : CC C) :
    priced N u (D+D) (P*(P*T)) (fun w => ((U w).Mᵀ *ᵥ eAll (U w)) i) := by
  have p := zero_le_one.trans r.size
  have t := zero_le_one.trans r.position
  exact read_matrix r.M.backward (f := fun w => eAll (U w)) r.all r.rate r.rate
    (by positivity) i

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.Physical
#print axioms XuGap.KernelJets.Physical.all
#print axioms XuGap.KernelJets.Physical.pull
#print axioms XuGap.KernelJets.Physical.complement
#print axioms XuGap.KernelJets.Physical.back
