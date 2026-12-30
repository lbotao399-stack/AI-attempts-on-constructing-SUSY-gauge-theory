import StressReadings.Table
import StressReadings.Charged

/-! Countably many compact vacuum packets suffice even without conservation or parity. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
/-- The full set of admissible profile pairs is sampled here, in place of a fixed wall. -/
structure Sampling (T : Theory) where
  table : Table T
  pairs : Set (Test × Test)
  cp : pairs.Countable
  sub : pairs ⊆ charged
  dense : charged ⊆ closure pairs

theorem sampling_exists (T : Theory) (hL : LabelSpaces T) : Nonempty (Sampling T) := by
  obtain ⟨Q⟩ := table_exists T hL
  obtain ⟨D, s, c, d⟩ := charged_dense
  exact ⟨⟨Q,D,c,s,d⟩⟩

abbrev Slot (S : Sampling T) :=
  Fin 4 × ↥S.table.labels × ↥S.pairs × ↥S.table.words

instance countableSlot (S : Sampling T) : Countable (Slot S) := by
  letI := S.table.cl.to_subtype
  letI := S.table.cw.to_subtype
  letI := S.cp.to_subtype
  unfold Slot
  infer_instance

def row (S : Sampling T) (i : Slot S) : Combo T :=
  packet T i.1 i.2.1 i.2.2.1 i.2.2.2

theorem row_compact (S : Sampling T) (i : Slot S) : row S i ∈ cpt T := by
  unfold row
  exact packet_compact (T := T) i.1 i.2.1 (p := i.2.2.1) (X := i.2.2.2)
    (S.sub i.2.2.1.property) (S.table.local_words i.2.2.2.property)

theorem row_iff (S : Sampling T) (F : Sector T) (hf : Fields F.theory) :
    StressCharge F.theory ↔ ∀ i : Slot S, vec F (row S i) = 0 := by
  rw [measured_iff hf]
  constructor
  · rintro hz ⟨ν,V,p,X⟩
    change vec F (packet T ν V p X) = 0
    rw [packet_eval, hz ν V p (S.sub p.property)]
    rfl
  intro hz ν V p hp
  have hv : V ∈ Submodule.span ℂ S.table.labels := S.table.span ▸ Submodule.mem_top
  refine measured_span (T := F.theory) ν p (B := S.table.labels) (fun W hw => ?_) hv
  refine measured_closure hf ν W (D := S.pairs) (fun q hq => ?_) (S.dense hp)
  refine total_end_zero (S.table.total F hf) _ (measured_adj hf ν W q) fun X _ Y hy => ?_
  rw [← packet_eval, show vec F (packet T ν W q Y) = 0 from hz ⟨ν,⟨W,hw⟩,⟨q,hq⟩,⟨Y,hy⟩⟩]
  simp

def square (S : Sampling T) (F : Sector T) (i : Slot S) : ℝ :=
  ‖(vec F (row S i) : F.H)‖ ^ 2

theorem square_nonneg (S : Sampling T) (F : Sector T) (i : Slot S) : 0 ≤ square S F i :=
  sq_nonneg _

theorem square_iff (S : Sampling T) (F : Sector T) (hf : Fields F.theory) :
    StressCharge F.theory ↔ ∀ i : Slot S, square S F i = 0 := by
  rw [row_iff S F hf]
  simp [square]

#print axioms StressReadings.Sampling
#print axioms StressReadings.sampling_exists
#print axioms StressReadings.Slot
#print axioms StressReadings.countableSlot
#print axioms StressReadings.row
#print axioms StressReadings.row_compact
#print axioms StressReadings.row_iff
#print axioms StressReadings.square
#print axioms StressReadings.square_nonneg
#print axioms StressReadings.square_iff

end StressReadings
