import XuGap.ScalarDensity

/-!
# Successive removal of cyclic spectral subspaces

Apply a new projection to the residual vector at each step. After
step n the nth generator and all its bounded multipliers have zero
residual. This uses neither a basis of H nor a separability condition.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H) [CompleteSpace H] (u : ℕ → H)

def JointSpectrum.remainder : ℕ → H →L[ℂ] H :=
  Nat.rec (motive := fun _ => H →L[ℂ] H) 1 fun n R =>
    R - (J.cyclicPart (R (u n))).comp R

def JointSpectrum.pivot (n : ℕ) : H := J.remainder u n (u n)

theorem JointSpectrum.remainder_succ (n : ℕ) (x : H) :
    J.remainder u (n+1) x = J.remainder u n x -
      J.cyclicPart (J.pivot u n) (J.remainder u n x) := by
  rfl

theorem JointSpectrum.remainder_read (n : ℕ) (x : H) {f} (hf : BoundedSymbol f) :
    J.remainder u n (J.read f x) = J.read f (J.remainder u n x) := by
  induction n with
  | zero => simp [remainder]
  | succ n ih => rw [J.remainder_succ,J.remainder_succ,ih,J.part_read _ _ hf,map_sub]

theorem JointSpectrum.remainder_zero {x : H} {m n : ℕ}
    (h : J.remainder u m x = 0) (hmn : m ≤ n) : J.remainder u n x = 0 := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [J.remainder_succ,ih,map_zero,sub_zero]

def JointSpectrum.finitePart : Submodule ℂ H where
  carrier := {x | ∃ n, J.remainder u n x = 0}
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    exact ⟨max m n,by rw [map_add,J.remainder_zero u hx (le_max_left _ _),
      J.remainder_zero u hy (le_max_right _ _),add_zero]⟩
  smul_mem' := by
    rintro c x ⟨m,hx⟩
    exact ⟨m,by rw [map_smul,hx,smul_zero]⟩

theorem JointSpectrum.generator_mem (n : ℕ) : u n ∈ J.finitePart u := by
  refine ⟨n+1,?_⟩
  rw [J.remainder_succ]
  exact sub_eq_zero.mpr (J.part_self _ (J.cyclic_self _)).symm

theorem JointSpectrum.finitePart_read {x : H} (h : x ∈ J.finitePart u)
    {f} (hf : BoundedSymbol f) : J.read f x ∈ J.finitePart u := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [J.remainder_read u n x hf,hn,map_zero]⟩

theorem JointSpectrum.split_measure (y x : H) :
    J.vectorMeasure x = J.vectorMeasure (x - J.cyclicPart y x) +
      J.vectorMeasure (J.cyclicPart y x) := by
  ext A hA
  rw [Measure.add_apply,J.setMeasure hA,J.setMeasure hA,J.setMeasure hA,map_sub,
    ← J.part_read y x (setSymbol_bounded hA),← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have a := Submodule.inner_left_of_mem_orthogonal
    (J.part_mem y (J.read (setSymbol A) x)) (J.part_perp y (J.read (setSymbol A) x))
  simp only [pow_two]
  rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ a,sub_add_cancel]

#print axioms XuGap.JointSpectrum.remainder_succ
#print axioms XuGap.JointSpectrum.remainder_read
#print axioms XuGap.JointSpectrum.remainder_zero
#print axioms XuGap.JointSpectrum.generator_mem
#print axioms XuGap.JointSpectrum.finitePart_read
#print axioms XuGap.JointSpectrum.split_measure

end XuGap
