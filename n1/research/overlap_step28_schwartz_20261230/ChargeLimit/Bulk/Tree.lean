import ChargeLimit.Bulk.Peel

/-! A spanning tree of the periodic box directed toward the last corner. Its outgoing edge uses the first coordinate with room to grow. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

def corner (N : ℕ+) : Lattice N := fun _ => ((N.val-1 : ℕ) : ZMod N.val)
def vertices (N : ℕ+) := (Finset.univ : Finset (Lattice N)).erase (corner N)
def movable (x : Lattice N) := Finset.univ.filter fun i => (x i).val + 1 < N.val

lemma vertex : x ∈ vertices N ↔ x ≠ corner N := by simp [vertices]

lemma exists_move (hx : x ≠ corner N) : (movable x).Nonempty := by
  by_contra he
  refine hx (funext fun i => ZMod.val_injective _ ?_)
  have hh : ¬ (x i).val + 1 < N.val :=
    fun h => he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hu := ZMod.val_lt (x i)
  rw [corner,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  omega

def dir (x : Lattice N) : Fin 4 :=
  if h : x ≠ corner N then (movable x).min' (exists_move h) else 0

lemma live (hx : x ≠ corner N) : (x (dir x)).val + 1 < N.val := by
  rw [dir,dif_pos hx]
  exact (Finset.mem_filter.mp (Finset.min'_mem (movable x) (exists_move hx))).2

lemma first (hx : x ≠ corner N) (hi : (x i).val + 1 < N.val) : dir x ≤ i := by
  rw [dir,dif_pos hx]
  exact Finset.min'_le (movable x) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

lemma fixed_coord (x : Lattice N) (he : i ≠ j) : (x + unitStep (N:=N) j : Lattice N) i = x i := by
  simp [unitStep,Pi.single_eq_of_ne he]

end ChargeLimit.Bulk
