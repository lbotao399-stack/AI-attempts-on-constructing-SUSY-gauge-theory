import KernelJets.Paired

/-! Derive the jet bound for every literal raw value, including the mismatch and the negative parts of the defect. Constants are independent of the ambient row count. -/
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

omit [DecidableEq C] in
include r in
theorem coarse_cost (p : C) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2) (fun w => coarseEnergy (U w) p) := by
  have a := pairs _ (fun i j => pair_cost
    (first_cost r (r.carry (p,i,j))) (first_cost r (r.coarse (p,i,j))))
  have b := half (pairs _ (fun i j => square (first_cost r (r.carry (p,i,j)))))
  have c := base_cost r (r.third p)
  have h := minus (minus a b) c
  refine raw_relax (a := 10) le_rfl ?_ r.rate
  convert! h using 1
  ring

omit [DecidableEq C] in
include r in
theorem mismatch_cost (p : C) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2) (fun w => mismatchEnergy (U w) p) :=
  raw_relax (a := 6) (by norm_num) (pairs _ (fun i j =>
    pair_cost (first_cost r (r.carry (p,i,j))) (mixed_cost r (p,i,j)))) r.rate

omit [DecidableEq C] in
include r in
theorem complement_cost (p : K) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2) (fun w => complementEnergy (U w) p) := by
  have v := half (square (second_cost r (r.complement p)))
  refine raw_relax (a := 1/2) (by norm_num) ?_ r.rate
  convert! v using 1
  ring

include r in
theorem defect_value (p : C) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2) (fun w => defectEnergy (U w) p) := by
  have q := half (pairs _ (fun i j => pair_cost
    (first_cost r (r.carry (p,i,j))) (defect_cost r (p,i,j))))
  refine raw_relax (a := 3) (by norm_num) ?_ r.rate
  convert! q using 1
  ring

include r in
theorem physical_energy (p : RawRow F B C K) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2) (fun w => rawValue (U w) p) := by
  rcases p with p|p|p|p|p|p
  · exact fine_cost r p
  · exact noise_cost r p
  · exact coarse_cost r p
  · exact mismatch_cost r p
  · exact complement_cost r p
  · exact defect_value r p

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.coarse_cost
#print axioms XuGap.KernelJets.mismatch_cost
#print axioms XuGap.KernelJets.complement_cost
#print axioms XuGap.KernelJets.defect_value
#print axioms XuGap.KernelJets.physical_energy
