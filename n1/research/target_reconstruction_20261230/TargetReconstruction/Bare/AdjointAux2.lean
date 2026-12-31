import TargetReconstruction.Bare.Nodes
import TargetReconstruction.Bare.AdjointAux1
namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareAdjoint

def edge (U : Links) (x y : Point) (g : SU2) : Prop :=
  (∃ i, y = x + Pi.single i 1 ∧ g = U (x,i)) ∨
  (∃ i, x = y + Pi.single i 1 ∧ g = (U (y,i))⁻¹)

lemma edge_rev {U x y g} (h : edge U x y g) : edge U y x g⁻¹ := by
  rcases h with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
  · exact Or.inr ⟨i, h, rfl⟩
  · exact Or.inl ⟨i, h, inv_inv _⟩

variable {M : Matrix (Fin 4) (Fin 4) ℤ} {U U' : Links}

lemma step (M : Matrix (Fin 4) (Fin 4) ℤ) (x : Point) (i l : Fin 4) :
    aboutOne M (x + Pi.single i 1) l = aboutOne M x l + M l i := by
  have h : (fun j => (x + Pi.single i 1 : Point) j - 1) =
      (fun j => x j - 1) + Pi.single i 1 := by
    funext j
    simp only [Pi.add_apply]
    omega
  unfold aboutOne
  rw [h, mulVec_add, mulVec_single_one, Pi.add_apply, col_apply, add_assoc]

def onEdges (M : Matrix (Fin 4) (Fin 4) ℤ) (U U' : Links) : Prop :=
  ∀ ⦃x y g⦄, edge U' x y g → edge U (aboutOne M x) (aboutOne M y) g

lemma of_edges (h : onEdges M U U') : PulledBack M U U' := by
  intro x i l
  have e := h (x := x) (y := x + Pi.single i 1) (g := U' (x,i))
    (Or.inl ⟨i, rfl, rfl⟩)
  have d := step M x i l
  rcases e with ⟨j, e, g⟩ | ⟨j, e, g⟩ <;>
    have v := congrFun e l <;> simp only [Pi.add_apply, Pi.single_apply] at v <;>
    by_cases hj : l = j
  · subst j; exact ⟨fun _ => g, by simp at v; omega⟩
  · simp [hj] at v; constructor <;> intro <;> exfalso <;> omega
  · subst j; exact ⟨by simp at v; omega, fun _ => g⟩
  · simp [hj] at v; constructor <;> intro <;> exfalso <;> omega

lemma on_edges (h : PulledBack M U U')
    (col : ∀ i, ∃ l, (M l i = 1 ∨ M l i = -1) ∧ ∀ j, j ≠ l → M j i = 0) :
    onEdges M U U' := by
  have f (x : Point) (i : Fin 4) :
      edge U (aboutOne M x) (aboutOne M (x + Pi.single i 1)) (U' (x,i)) := by
    obtain ⟨l, p | n, z⟩ := col i
    · refine Or.inl ⟨l, ?_, (h x i l).1 p⟩
      funext j
      by_cases hj : j = l
      · subst j; simp [step, p]
      · simp [step, hj, z j hj]
    · refine Or.inr ⟨l, ?_, (h x i l).2 n⟩
      funext j
      by_cases hj : j = l
      · subst j; simp [step, n]
      · simp [step, hj, z j hj]
  rintro x y g (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
  · exact f x i
  · exact edge_rev (f y i)

lemma about_mul (M N : Matrix (Fin 4) (Fin 4) ℤ) (x : Point) :
    aboutOne (M * N) x = aboutOne M (aboutOne N x) := by
  funext j
  simp [aboutOne, mulVec_mulVec]

def pull (U : Links) : Links := fun e =>
  if e.2 = 3 then (U (aboutOne flipMatrix (e.1 + Pi.single e.2 1), e.2))⁻¹
  else U (aboutOne flipMatrix e.1, e.2)

lemma pulled (U : Links) : PulledBack flipMatrix U (pull U) := by
  intro x i l
  by_cases h : l = i
  · subst l
    by_cases hi : i = 3 <;> simp [pull, flipMatrix, hi]
  · simp [flipMatrix, h]

lemma pull_unique (h : PulledBack flipMatrix U U') : U' = pull U := by
  funext ⟨x, i⟩
  by_cases hi : i = 3
  · exact ((h x i i).2 (by simp [flipMatrix, hi])).trans
      ((pulled U x i i).2 (by simp [flipMatrix, hi])).symm
  · exact ((h x i i).1 (by simp [flipMatrix, hi])).trans
      ((pulled U x i i).1 (by simp [flipMatrix, hi])).symm

lemma pull_edges (U : Links) : onEdges flipMatrix U (pull U) := by
  apply on_edges (pulled U)
  intro i
  refine ⟨i, ?_, fun j h => by simp [flipMatrix, h]⟩
  by_cases hi : i = 3 <;> simp [flipMatrix, hi]

lemma compose {N : Matrix (Fin 4) (Fin 4) ℤ} {U'' : Links}
    (h : onEdges M U U') (k : onEdges N U' U'') : onEdges (M * N) U U'' := by
  intro x y g e
  rw [about_mul, about_mul]
  exact h (k e)

lemma pull_sq (U : Links) : pull (pull U) = U := by
  have h := compose (pull_edges U) (pull_edges (pull U))
  rw [flip_sq] at h
  funext ⟨x, i⟩
  have a : aboutOne 1 x = x := by funext j; simp [aboutOne]
  simpa only [a] using (of_edges h x i i).1 (by simp)

lemma pulled_swap (h : PulledBack (flipMatrix * M * flipMatrix) U U')
    (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (he : ∀ l i, M l i = if l = σ i then s i else 0) :
    PulledBack M (pull U) (pull U') := by
  have e : onEdges (flipMatrix * M * flipMatrix) U U' := by
    apply on_edges h
    intro i
    refine ⟨σ i, ?_, fun j hj => ?_⟩
    · rw [flipMatrix, mul_diagonal, diagonal_mul, he, if_pos rfl]
      rcases hs i with a | a <;> rw [a] <;> split_ifs <;> norm_num
    · simp [flipMatrix, mul_diagonal, diagonal_mul, he, hj]
  have p := pull_edges (pull U)
  rw [pull_sq] at p
  have k := compose (compose p e) (pull_edges U')
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, flip_sq, Matrix.one_mul,
    Matrix.mul_assoc, flip_sq, Matrix.mul_one] at k
  exact of_edges k

lemma turns_unique {A B : SL2} {N : Matrix (Fin 4) (Fin 4) ℤ}
    (h : Turns A B (M.map Int.cast)) (k : Turns A B (N.map Int.cast)) : M = N := by
  apply Matrix.map_injective (Int.cast_injective (α := ℝ))
  apply Matrix.mulVec_injective
  funext x
  exact congrArg (fun y : Space => y.ofLp)
    (Periodic.Point.quat_inj ((h (WithLp.toLp 2 x)).trans (k (WithLp.toLp 2 x)).symm))

end BareAdjoint
end
end TargetReconstruction
