import StressReadings.Table

/-! Equivalence on each sector and on the original theory. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
theorem walls_of_table (Q : Table T) (F : Sector T) (hf : Fields F.theory)
    (hz : ∀ i, reading Q F i = 0) : AllWalls F.theory := by
  intro n ν V h hh
  have hv : V ∈ Submodule.span ℂ Q.labels := Q.span ▸ Submodule.mem_top
  refine defect_span (T := F.theory) n ν h (B := Q.labels) (fun W hw => ?_) hv
  refine defect_closure hf n ν W (D := Q.tests n) (fun g hg => ?_) (Q.dense n hh)
  refine zero_of_probes F hf (Q.total F hf) n ν W g fun X hx Y hy j => ?_
  exact hz ⟨n, ν, ⟨W,hw⟩, ⟨g,hg⟩, ⟨X,hx⟩, ⟨Y,hy⟩, j⟩

/-- Only the field axioms are needed for this implication. -/
theorem words_of_table (Q : Table T) (F : Sector T) (hf : Fields F.theory)
    (hz : ∀ i, reading Q F i = 0) : StressWords F.theory :=
  words_of_walls (walls_of_table Q F hf hz)

theorem sector_iff (Q : Table T) (F : Sector T)
    (hf : Fields F.theory) (hl : Locality F.theory)
    (even : ∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν)
    (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) :
    StressCharge F.theory ↔ ∀ i, reading Q F i = 0 :=
  ⟨fun h => reading_zero Q F h,
    fun h => charge_of_walls hf hl even cons (walls_of_table Q F hf h)⟩

theorem theory_iff (Q : Table T) (hf : Fields T) (hl : Locality T)
    (even : ∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν)
    (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) :
    StressCharge T ↔ ∀ i, reading Q (whole T) i = 0 :=
  sector_iff Q (whole T) hf hl even cons

theorem one_table (T : Theory) (hL : LabelSpaces T)
    (even : ∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν)
    (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) :
    ∃ Q : Table T, ∀ F : Sector T, Fields F.theory → Locality F.theory →
      (StressCharge F.theory ↔ ∀ i, reading Q F i = 0) := by
  obtain ⟨Q⟩ := table_exists T hL
  exact ⟨Q, fun F hf hl => sector_iff Q F hf hl even cons⟩

#print axioms StressReadings.walls_of_table
#print axioms StressReadings.words_of_table
#print axioms StressReadings.sector_iff
#print axioms StressReadings.theory_iff
#print axioms StressReadings.one_table

end StressReadings
