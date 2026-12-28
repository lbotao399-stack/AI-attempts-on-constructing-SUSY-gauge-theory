import XuGap.ProjectedClosed

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Detect a nonempty eigenspace and locate every squared height
-/

theorem nonzero_projector {I : Type} [Fintype I] [DecidableEq I]
    {A P : Matrix I I ℂ} (p : ZeroProjection A P) : P ≠ 0 ↔ A.det = 0 := by
  constructor
  · intro h
    by_contra d
    have t := Matrix.mul_nonsing_inv_cancel_right A P (isUnit_iff_ne_zero.mpr d)
    rw [p.left,zero_mul] at t
    exact h t.symm
  · intro h t
    obtain ⟨B,q,_⟩ := p.witness
    rw [t,sub_zero] at q
    exact Matrix.det_ne_zero_of_right_inverse q.symm h

theorem row_positive {I : Type} [Fintype I] {x : Test I} (h : x ≠ 0) :
    0 < rowPower x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i,mem_univ _,lt_of_le_of_ne (Complex.normSq_nonneg _)
      (Ne.symm (mt Complex.normSq_eq_zero.mp hi))⟩

variable {n : ℕ} [NeZero n] {U : Config n} {β s : ℝ}

theorem atom_root (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    atom U s ≠ 0 ↔ (singularGram U - (s:ℂ) • 1).det = 0 :=
  nonzero_projector (atom_fibre ha s)

theorem atom_range (ha : gaugeDensity β U ≠ 0) (h : atom U s ≠ 0) : 0 ≤ s ∧ s ≤ 1 := by
  obtain ⟨S,q⟩ := original_resolution ha
  have hs : s ∈ S := by
    by_contra hu
    exact h (outside_resolution ha q hu)
  refine ⟨q.1 s hs,?_⟩
  by_contra! t
  have a := zero_lt_one.trans t
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show entriesOf (atom U s) ≠ 0 from h)
  let x := unitRow i
  have u : 0 < rowPower (x ᵥ* atom U s) := by
    apply row_positive
    rw [show x = unitRow i from rfl,unitRow,Matrix.single_one_vecMul]
    exact hi
  have g := rowPower_nn (x ᵥ* lineAtom U s)
  rw [line_power ha a,sub_nonneg] at g
  have e : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ t
  exact (not_lt_of_ge g) (by simpa only [one_mul] using mul_lt_mul_of_pos_right e u)

#print axioms XuGap.OriginalMeasure.Occupied.nonzero_projector
#print axioms XuGap.OriginalMeasure.Occupied.row_positive
#print axioms XuGap.OriginalMeasure.Occupied.atom_root
#print axioms XuGap.OriginalMeasure.Occupied.atom_range

end XuGap.OriginalMeasure.Occupied
