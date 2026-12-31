import ChargeLimit.SectorSupport
import ChargeLimit.SectorLetters
import ChargeLimit.ContactSmooth

/-! The simultaneous auxiliary prescription gives exact integer
selection even with repetitions. At distinct sites it is the
literal product in the target. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}

def total (l : Fin k → Paper.Field) := ∑ i, charge (l i)

def word (l : Fin k → Paper.Field) (x : Fin k → Lattice N) (U : GaugeField (N*2)) :=
  (List.ofFn fun i => bare (x i) U (l i)).prod

lemma total_abs (l : Fin k → Paper.Field) : |total l| ≤ 2*(k:ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => charge_abs (l i)).trans_eq ?_
  simp [mul_comm]

theorem word_charge (l : Fin k → Paper.Field) (x : Fin k → Lattice N) (U : GaugeField (N*2)) :
    Homogeneous (total l) (word l x U) := by
  induction k with
  | zero => simpa [total,word] using Homogeneous.one N
  | succ k ih =>
    rw [total,Fin.sum_univ_succ,word,List.ofFn_succ,List.prod_cons]
    exact Homogeneous.mul (fun t => letter t (x 0) U (l 0))
      (ih (fun i => l i.succ) (fun i => x i.succ))

lemma raw_id (l : Fin k → Paper.Field) (x : Fin k → Lattice N) (U : GaugeField (N*2)) :
    rawWord 1 U (sites l x) = word l x U := by
  have h (p : Lattice N × Paper.Field) : raw 1 p.1 U p.2 = bare p.1 U p.2 := by
    simp [raw,Matrix.one_apply,ite_smul]
  simp only [rawWord,h,sites,List.map_ofFn,word]
  rfl

lemma prepared (l : Fin k → Paper.Field) (x : Fin k → Lattice N) (U : GaugeField (N*2)) :
    complete 1 U (sites l x) = average N (word l x U) := by
  rw [complete,raw_id]

theorem separated (Z : MatrixZ) (l : Fin k → Paper.Field) {x : Fin k → Lattice N}
    (hx : Function.Injective x) (U : GaugeField (N*2)) :
    complete Z U (sites l x) = letters Z l x U := by
  rw [complete,average_disjoint _ _ _ (sites_nodup hx l),sites_literal]

end ChargeLimit.Sector
