import ChargeLimit.SectorExpansion

/-! Even a completely arbitrary function of the trace reduces to a
finite table when it multiplies the signed density of a fixed word. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}

def index (U : GaugeField (N*2)) := latticeIndex (opposite N) (fermionLinks U)

def density (β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) (U : GaugeField (N*2)) :=
  weighted β c (fun V => complete Z V (sites l x)) U

theorem pure_support (hc : IsCutoff c) (h : density β c 1 l x U ≠ 0) :
    index U = total l := by
  have he : (wilsonWeight β c U : ℂ) *
      reading (opposite N) (fermionLinks U) (average N (word l x U)) ≠ 0 := by
    simp only [density,weighted] at h
    rw [prepared] at h
    exact h
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp he
  exact (word_charge l x U).support _ _
    ((wilsonFamily N β hc).regular U (by exact_mod_cast hu)) hv

theorem density_sum (β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) (U : GaugeField (N*2)) :
    density β c Z l x U = ∑ m, entry Z l m * density β c 1 m x U := by
  simp only [density,weighted]
  rw [expansion]
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _

theorem weighted_sum (hc : IsCutoff c) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) (U : GaugeField (N*2)) :
    f (index U) * density β c Z l x U =
      ∑ m, (f (total m) * entry Z l m) * density β c 1 m x U := by
  rw [density_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : density β c 1 m x U = 0
  · simp [h]
  rw [pure_support hc h,mul_assoc]

theorem support (hc : IsCutoff c) (h : density β c Z l x U ≠ 0) :
    ∃ m, entry Z l m ≠ 0 ∧ index U = total m := by
  rw [density_sum] at h
  obtain ⟨m,_,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m,(mul_ne_zero_iff.mp hm).1,pure_support hc (mul_ne_zero_iff.mp hm).2⟩

end ChargeLimit.Sector
