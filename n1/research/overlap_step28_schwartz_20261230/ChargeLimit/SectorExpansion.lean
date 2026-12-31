import ChargeLimit.SectorWords

/-! Multilinear expansion in input columns, preserving the order of
the Grassmann factors. No grading restriction is placed on Z. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}

def entry (Z : MatrixZ) (l m : Fin k → Paper.Field) := ∏ i, Z (l i) (m i)

lemma head (Z : MatrixZ) (l : Fin (k+1) → Paper.Field) (x : Fin (k+1) → Lattice N)
    (U : GaugeField (N*2)) :
    rawWord Z U (sites l x) = raw Z (x 0) U (l 0) *
      rawWord Z U (sites (fun i => l i.succ) (fun i => x i.succ)) := by
  rw [rawWord,sites,List.ofFn_succ,List.map_cons,List.prod_cons]
  rfl

theorem raw_expansion (Z : MatrixZ) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) :
    rawWord Z U (sites l x) = ∑ m, entry Z l m • word m x U := by
  induction k with
  | zero => simp [rawWord,sites,word,entry]
  | succ k ih =>
    rw [head,← (Fin.consEquiv (fun _ : Fin (k+1) => Paper.Field)).sum_comp,
      Fintype.sum_prod_type,ih,raw,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_smul_comm,entry,entry,Fin.prod_univ_succ,word,word,List.ofFn_succ,
      List.prod_cons]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]

theorem expansion (Z : MatrixZ) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) :
    complete Z U (sites l x) = ∑ m, entry Z l m • complete 1 U (sites m x) := by
  rw [complete,raw_expansion,map_sum]
  simp only [map_smul,prepared]

end ChargeLimit.Sector
