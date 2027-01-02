import PhysicalWindows.Windows
import OriginalActualFullGramEnergy851

/-! All scalar rows of a common parent have the same possible reads. Row retention uses the whole set before evaluating a coefficient. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851 ActualFiniteSU2OverlapU01
variable {n : ℕ} {I F : Type} [Fintype F]
    {W : Windows I (Coordinate n)} {V : Rows (Coordinate n) F}
    {read : F → Finset (Link n)} {live fixed : Finset (Link n)}
    {offset : Coordinate n → ℝ}

def parents (live : Finset (Link n)) (read : F → Finset (Link n)) : Finset F := by
  classical
  exact Finset.univ.filter fun j => ¬ Disjoint (read j) live

theorem selected {j : F} : j ∈ parents live read ↔ ∃ f ∈ read j, f ∈ live := by
  classical
  simp only [parents,Finset.mem_filter,Finset.mem_univ,true_and,Finset.disjoint_left]
  push Not
  rfl

theorem common {j k : F} (eq : read j = read k) :
    j ∈ parents live read ↔ k ∈ parents live read := by
  rw [selected,selected,eq]

def held (fixed : Finset (Link n)) (offset : Coordinate n → ℝ)
    (V : Rows (Coordinate n) F) : Rows (Coordinate n) F where
  L := V.L
  f j := V.f j + ∑ z ∈ activeSet fixed, V.L j z * offset z

def keep (live : Finset (Link n)) (read : F → Finset (Link n))
    (V : Rows (Coordinate n) F) : Rows (Coordinate n) (parents live read) where
  L j := V.L j.val
  f j := V.f j.val

def possible (V : Rows (Coordinate n) F) (read : F → Finset (Link n)) :=
  ∀ j z, z.1 ∉ read j → V.L j z = 0

omit [Fintype F] in
theorem hold_exact (mask : W.active = activeSet live) (dis : Disjoint live fixed)
    (u : Coordinate n → ℝ) (j : F) :
    selectedLinearValue W (held fixed offset V) j u + (held fixed offset V).f j =
      V.f j + ∑ z, V.L j z * (if z.1 ∈ live then u z else if z.1 ∈ fixed then offset z else 0) := by
  have s : (∑ z ∈ activeSet fixed, V.L j z * offset z) =
      ∑ z, if z.1 ∈ fixed then V.L j z * offset z else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext
    simp [activeSet]
  unfold selectedLinearValue
  simp only [held,s,Windows.coeff,mask]
  simp only [activeSet,Finset.mem_product,Finset.mem_univ,and_true]
  rw [← add_assoc,add_comm _ (V.f j),add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : z.1 ∈ live
  · simp [h,Finset.disjoint_left.mp dis h]
  by_cases g : z.1 ∈ fixed <;> simp [h,g]

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.parents
#print axioms XuGap.PhysicalWindows.selected
#print axioms XuGap.PhysicalWindows.common
#print axioms XuGap.PhysicalWindows.held
#print axioms XuGap.PhysicalWindows.keep
#print axioms XuGap.PhysicalWindows.possible
#print axioms XuGap.PhysicalWindows.hold_exact
