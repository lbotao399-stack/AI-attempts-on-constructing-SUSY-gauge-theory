import TargetProductAtlas.DenseInputs
import TargetProductAtlas.Cofinal

/-! Only countably many words are needed. Each factor table is chosen once for its compact box. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {k : ℕ} {D : Box k}


abbrev SlotTable (k : ℕ) := Fin k → ℕ

def table (p : RegionCode k) : SlotTable k → Inputs (blocks p.val) :=
  Classical.choose (dense_tuples p.property)

theorem dense_table (p : RegionCode k) : DenseRange (table p) :=
  Classical.choose_spec (dense_tuples p.property)

def sample (p : RegionCode k) (i : SlotTable k) : Factors k := vals (table p i)

theorem sample_in (p : RegionCode k) (i : SlotTable k) :
    InBox (sample p i) (blocks p.val) :=
  fun j => (table p i j).property

theorem sample_cuts (p : RegionCode k) (i : SlotTable k) : Cuts (sample p i) :=
  ⟨_,p.property,sample_in p i⟩

abbrev ReadingIndex := Σ k, (Fin k → Paper.Field) × RegionCode k × SlotTable k

theorem countable_index : Countable ReadingIndex := inferInstance

theorem covers_factor {u : Factors k} (hu : Cuts u) :
    ∃ p : RegionCode k, InBox u (blocks p.val) := by
  obtain ⟨D,h,hi⟩ := hu
  obtain ⟨p,hp,he⟩ := cofinal h
  exact ⟨⟨p,hp⟩,fun i => (show tsupport (u i) ⊆ D i from hi i).trans (he i)⟩

end
end TargetReconstruction.UniformOrder
