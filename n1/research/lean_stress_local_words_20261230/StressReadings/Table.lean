import StressReadings.Continuity
import StressReadings.Cofinal

/-! One countable test table for the mixture and every sector with the given labels. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
/-- The data are chosen in the label and test spaces, before a sector is specified. -/
structure Table (T : Theory) where
  labels : Set T.L
  words : Set (Combo T)
  tests : ℕ → Set Test
  cl : labels.Countable
  cw : words.Countable
  ct : ∀ n, (tests n).Countable
  span : Submodule.span ℂ labels = ⊤
  local_words : words ⊆ cpt T
  total : ∀ F : Sector T, Fields F.theory → Total F words
  inside : ∀ n, tests n ⊆ {h : Test | InDiamond n h}
  dense : ∀ n : ℕ, {h : Test | InDiamond n h} ⊆ closure (tests n)

theorem table_exists (T : Theory) (hL : LabelSpaces T) : Nonempty (Table T) := by
  obtain ⟨B, cB, sB⟩ := labels_span hL
  obtain ⟨A, cA, sub, total⟩ := common_words T hL
  choose D sd cd hd using dense_batch
  exact ⟨⟨B, A, D, cB, cA, cd, sB, sub, total, sd, hd⟩⟩

/-- No sector, continuous parameter or unbounded radius choice occurs in an index. -/
abbrev Index (Q : Table T) :=
  Σ n : ℕ, Fin 4 × ↥Q.labels × ↥(Q.tests n) × ↥Q.words × ↥Q.words × Fin 4

instance countableIndex (Q : Table T) : Countable (Index Q) := by
  letI := Q.cl.to_subtype
  letI := Q.cw.to_subtype
  letI : ∀ n, Countable ↥(Q.tests n) := fun n => (Q.ct n).to_subtype
  unfold Index
  infer_instance

def probe (Q : Table T) (i : Index Q) : Combo T :=
  let ⟨_, _, _, _, X, Y, j⟩ := i
  probes X Y j

theorem probe_compact (Q : Table T) (i : Index Q) : probe Q i ∈ cpt T := by
  rcases i with ⟨_, _, _, _, X, Y, j⟩
  exact compact_probes (Q.local_words X.property) (Q.local_words Y.property) j

/-- The actual diagonal matrix element on one row. -/
def reading (Q : Table T) (F : Sector T) (i : Index Q) : ℂ :=
  let ⟨n, ν, V, h, _, _, _⟩ := i
  diagonal F n ν V h (probe Q i)

theorem reading_zero (Q : Table T) (F : Sector T) (hs : StressCharge F.theory) (i : Index Q) :
    reading Q F i = 0 := by
  rcases i with ⟨n, ν, V, h, X, Y, j⟩
  exact wall_diag_zero F hs n ν V h (Q.inside n h.property) (probes X Y j)

#print axioms StressReadings.Table
#print axioms StressReadings.table_exists
#print axioms StressReadings.Index
#print axioms StressReadings.countableIndex
#print axioms StressReadings.probe
#print axioms StressReadings.probe_compact
#print axioms StressReadings.reading
#print axioms StressReadings.reading_zero

end StressReadings
