import ChargeLimit.WardAppend

/-! Move the rightmost field to the left across a word.
The scalar contact in the bilinear contributes with even parity. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
variable {J : Current N}
open Ordered Filter
open scoped SchwartzMap Topology
variable {a : ℝ} {g : 𝓢(Points (k+1),ℂ)} {L : Regulators}
open Physical (sign parity sign_sq)
variable {j : Fin (k+1)} {b : Paper.Field} {p : Lattice N}

lemma word_square (l : Fin k → Paper.Field) : wordSign l * wordSign l = 1 := by
  rw [wordSign,← Finset.prod_mul_distrib]
  simp only [sign_sq,Finset.prod_const_one]

lemma cross_one (hz : Graded Z) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) (c : Paper.Component N) :
    letters Z l x U * gluino c = wordSign l • (gluino c * letters Z l x U) := by
  change letters Z l x U * gen c = _
  rw [swap_involute]
  change gluino c * flip N (letters Z l x U) = _
  rw [flip_letters hz,mul_smul_comm]

lemma cross_two (hz : Graded Z) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) (c d : Paper.Component N) :
    letters Z l x U * (gluino c * gluino d) =
      gluino c * gluino d * letters Z l x U := by
  rw [← mul_assoc,cross_one hz,smul_mul_assoc,mul_assoc,cross_one hz,
    mul_smul_comm,smul_smul,word_square,one_smul,mul_assoc]

def cross (r : ℂ) (b : Paper.Field) : ℂ := if parity b then r else 1

lemma cross_field (hz : Graded Z) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) (p : Lattice N) (b : Paper.Field) :
    letters Z l x U * latticeField p U b =
      cross (wordSign l) b • (latticeField p U b * letters Z l x U) := by
  cases b with
  | bilinear a =>
    simp only [latticeField,cross,parity,Bool.false_eq_true,ite_false,one_smul,
      mul_sub,sub_mul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      cross_two hz,mul_one,one_mul]
  | strength ρ σ s =>
    simp only [latticeField,cross,parity,ite_true,Finset.sum_mul,Finset.mul_sum,
      Finset.smul_sum,smul_mul_assoc,mul_smul_comm,cross_one hz]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma cross_mixed (hz : Graded Z) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) (p : Lattice N) (b : Paper.Field) :
    letters Z l x U * Finite.mixed Z p U b =
      cross (wordSign l) b • (Finite.mixed Z p U b * letters Z l x U) := by
  simp only [Finite.mixed,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    Finset.smul_sum,cross_field hz]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases he : b.fermionic ↔ d.fermionic
  · have hh : parity b = parity d := by
      cases b <;> cases d <;> simp_all [Paper.Field.fermionic,parity]
    rw [cross,cross,hh,smul_comm]
  rw [hz _ _ he,zero_smul,zero_smul,smul_zero]

end ChargeLimit.LatticeWard
