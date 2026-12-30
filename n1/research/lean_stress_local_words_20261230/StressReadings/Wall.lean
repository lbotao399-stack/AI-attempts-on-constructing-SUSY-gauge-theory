import Map.StressFromWords
import LatticeDag.SectorNodes

/-! A fixed stress reading on the original smooth domain. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
/-- The prescribed wall uses only the diamond index. It is independent of the theory. -/
def wall (n : ℕ) : Test := Classical.choose exists_test (fixedProfile (n + 1))

theorem wall_eval (n : ℕ) (x : E4) :
    wall n x = ((fixedProfile (n + 1)).val x : ℂ) :=
  Classical.choose_spec exists_test _ (fixedProfile_compact (by simp)) _

/-- Subtract the generator on its original common smooth domain. -/
def diff (T : Theory) (n : ℕ) (ν : Fin 4) : Module.End ℂ T.U.smooth :=
  T.field (T.momentumDensity ν) (wall n) - T.U.P ν

def defect (T : Theory) (n : ℕ) (ν : Fin 4) (V : T.L) (h : Test) : Module.End ℂ T.U.smooth :=
  ad T (T.field V h) (diff T n ν)

theorem diff_adj (hf : Fields T) (n : ℕ) (ν : Fin 4) : HasAdj (diff T n ν) :=
  (adj_field hf _ _).sub (adj_P ν)

theorem defect_adj (hf : Fields T) (n : ℕ) (ν : Fin 4) (V : T.L) (h : Test) :
    HasAdj (defect T n ν V h) := by
  have a := diff_adj hf n ν
  have b := adj_field hf V h
  exact (a.mul b).sub (b.mul a)

/-- A word may be a finite complex combination. Its two occurrences are identical. -/
def diagonal (F : Sector T) (n : ℕ) (ν : Fin 4) (V : T.L) (h : Test) (X : Combo T) : ℂ :=
  ⟪(vec F X : F.H), (defect F.theory n ν V h (vec F X) : F.H)⟫_ℂ

theorem dense_batch (n : ℕ) :
    ∃ A ⊆ {h : Test | InDiamond n h}, A.Countable ∧ {h : Test | InDiamond n h} ⊆ closure A := by
  apply dense_part
  exact compact_separable.mono fun _ hh => diamond_cpt hh

#print axioms StressReadings.wall
#print axioms StressReadings.wall_eval
#print axioms StressReadings.diff
#print axioms StressReadings.defect
#print axioms StressReadings.diff_adj
#print axioms StressReadings.defect_adj
#print axioms StressReadings.diagonal
#print axioms StressReadings.dense_batch

end StressReadings
