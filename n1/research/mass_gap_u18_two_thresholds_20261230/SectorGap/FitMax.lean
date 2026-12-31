import SectorGap.FitMinor

/-!
# Interpolating at a maximum determinant

The d coordinate inequalities are included in the system. Thus even
a family with no actual readings has a nonsingular comparison matrix.
Finiteness here refers only to the subsystem being examined.
-/

noncomputable section
namespace SectorGap.Fit
open Matrix

variable {d : ℕ} {I J : Type*}

def coord (i : Fin d) : Row d := (0, Pi.single i 1)

theorem error_coord (v : Coeff d) (i) : error (coord i) v = ‖v i‖ := by
  simp [error,coord,predict,Pi.single_apply]

theorem identity : matrix (coord (d := d)) = 1 := by
  ext i j
  simp [matrix,coord,Pi.single_apply,one_apply,eq_comm]

theorem replace (u : I → Row d) (a : Fin d → I) (i : Fin d) (j : I) :
    matrix (u ∘ Function.update a i j) = (matrix (u ∘ a)).updateRow i (u j).2 := by
  ext r k
  by_cases hr : r = i
  · subst r
    rw [Matrix.updateRow_self]
    simp [matrix]
  · rw [Matrix.updateRow_ne hr]
    simp [matrix,hr]

def Compatible (u : I → Row d) : Prop :=
  ∀ (a : Fin d → I) (j : I), gap (u ∘ a) (u j) ≤ 0

theorem Compatible.restrict {u : I → Row d} (h : Compatible u) (p : J → I) :
    Compatible (u ∘ p) :=
  fun a j => h (p ∘ a) (p j)

theorem Compatible.finite [Finite I] {u : I → Row d}
    (h : Compatible u) (e : Fin d → I) (he : u ∘ e = coord) :
    ∃ v : Coeff d, ∀ j, error (u j) v ≤ (d : ℝ) + 1 := by
  classical
  let _ := Fintype.ofFinite I
  let volume (a : Fin d → I) := ‖(matrix (u ∘ a)).det‖
  obtain ⟨a,_,maximal⟩ := Finset.univ.exists_max_image volume ⟨e,Finset.mem_univ _⟩
  have pos : (matrix (u ∘ a)).det ≠ 0 := by
    apply norm_pos_iff.mp
    apply lt_of_lt_of_le _ (maximal e (Finset.mem_univ e))
    simp [volume,he,identity]
  refine ⟨solve (u ∘ a), fun j => interpolated _ _ pos (fun i => ?_) (h a j)⟩
  rw [minor_eq,← replace]
  exact maximal _ (Finset.mem_univ _)

#print axioms SectorGap.Fit.error_coord
#print axioms SectorGap.Fit.identity
#print axioms SectorGap.Fit.replace
#print axioms SectorGap.Fit.Compatible.restrict
#print axioms SectorGap.Fit.Compatible.finite
end SectorGap.Fit
