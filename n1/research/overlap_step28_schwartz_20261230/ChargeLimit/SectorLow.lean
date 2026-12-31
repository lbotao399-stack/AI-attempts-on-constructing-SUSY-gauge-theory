import ChargeLimit.SectorWeight
import ChargeLimit.SectorSamples

/-! Every graded reading with fewer than four gluino factors
in its top degree sees only the zero index on a protected lattice. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap
variable {L : Regulators} {g : 𝓢(Points k,ℂ)}

theorem low_measured (hw : IndexWindow N c) (hz : Graded Z) (hd : budget l < 4)
    (β : ℝ) (f : ℂ → ℂ) (x : Fin k → Lattice N) :
    measured β c f Z l x = f 0 * expectation β c (letters Z l x) := by
  have he (U : GaugeField (N*2)) :
      f (index U) * weighted β c (letters Z l x) U =
        f 0 * weighted β c (letters Z l x) U := by
    by_cases h : weighted β c (letters Z l x) U = 0
    · rw [h,mul_zero,mul_zero]
    obtain ⟨j,hj,⟨m,rfl⟩,hb⟩ := sharp_support hw hz h
    have hm : m = 0 := by have hb' := abs_le.mp hb; omega
    rw [hj,hm,mul_zero,Int.cast_zero]
  simp_rw [measured,he]
  rw [integral_const_mul,mul_div_assoc]
  rfl

theorem low (hw : IndexWindow N c) (hz : Graded Z) (hd : budget l < 4)
    (a β : ℝ) (f : ℂ → ℂ) (g : Points k → ℂ) :
    observed N a β c f Z l g = f 0 * latticeCorrelation (N:=N) a β c Z l g := by
  rw [← literal_unweighted]
  simp only [observed,low_measured hw hz hd,one_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem strength_pair (hw : IndexWindow N c) (hz : Graded Z) (a β : ℝ) (f : ℂ → ℂ)
    (l : Fin 2 → Paper.Field) (h : ∃ i, (l i).fermionic) (g : Points 2 → ℂ) :
    observed N a β c f Z l g = f 0 * latticeCorrelation (N:=N) a β c Z l g := by
  apply low hw hz
  rw [budget,Fin.sum_univ_two]
  rw [Fin.exists_fin_two] at h
  cases he : l 0 <;> cases hf : l 1 <;>
    simp_all only [cost,Paper.Field.fermionic] <;> first | decide | tauto

end ChargeLimit.Sector
