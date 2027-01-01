import ChargeLimit.WhitneyForce
import ChargeLimit.WhitneyCorners

/-! Frames and exact nearest neighbors on the sixteen sublattices. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}

structure Frame (i j k l : Fin 4) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

lemma complete (h : i ≠ j) : ∃ k l, Frame i j k l := by
  have he : ∀ a b : Fin 4, a ≠ b → ∃ k l : Fin 4,
      a ≠ k ∧ a ≠ l ∧ b ≠ k ∧ b ≠ l ∧ k ≠ l := by decide
  obtain ⟨k,l,a,b,c,d,e⟩ := he i j h
  exact ⟨k,l,h,a,b,c,d,e⟩

lemma Frame.basis (F : Frame i j k l) : ({i,j,k,l}:Finset _) = Finset.univ := by
  apply Finset.eq_univ_of_card
  simp [F.ij,F.ik,F.il,F.jk,F.jl,F.kl]

lemma Frame.sum (F : Frame i j k l) (a : Fin 4 → ℝ) :
    ∑ d, a d = a i + a j + a k + a l := by
  rw [← F.basis]
  simp [F.ij,F.ik,F.il,F.jk,F.jl,F.kl,add_assoc]

lemma Frame.exhaust (F : Frame i j k l) (a : Fin 4) :
    a = i ∨ a = j ∨ a = k ∨ a = l := by
  have h := Finset.mem_univ a
  rw [← F.basis] at h
  simpa using h

lemma prev_hi (x : Sites N) (h : b d = true) :
    node x b - unitStep d = node x (lo b d) := by
  apply sub_eq_iff_eq_add.mpr
  rw [Whitney.next_node,Whitney.hi_eq h]

lemma prev_lo (x : Sites N) (h : b d = false) :
    node x b - unitStep d = node (x-unitStep d) (hi b d) := by
  apply sub_eq_iff_eq_add.mpr
  rw [Whitney.step_hi _ (hi_self b d),sub_add_cancel,Whitney.lo_hi,Whitney.lo_eq h]

end ChargeLimit.AxialSchur
