import BoundaryWords.Fundamental

/-! The hopping matrices have uniformly bounded absolute row sums. The two sides of the AP seam use advance and retreat separately. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01
variable [NeZero n] {x y : Site n} {U : Config n} {a : ℝ}

theorem shift_entry (U : Config n) (μ : Fin 4) (i j : Slot n) : ‖shift U μ i j‖ ≤ 1 :=
  (entry_bound _ _ _).trans_eq
    (XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (actual_shift_unitaryL U μ))

omit [NeZero n] in
theorem sparse_three (M : Op n) (i : Slot n) (x : Site n) (α : Fin 4)
    (h : ∀ j, M i j ≠ 0 → j.1 = x ∧ j.2.1 = α)
    (b : ∀ j, ‖M i j‖ ≤ 1) :
    ∑ j, ‖M i j‖ ≤ 3 := by
  let s := Finset.univ.image (fun a : Fin 3 => (x,α,a))
  have e : ∑ j, ‖M i j‖ = ∑ j ∈ s, ‖M i j‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ g
    rw [norm_eq_zero]
    by_contra r
    obtain ⟨hx,ha⟩ := h _ r
    exact g (Finset.mem_image.mpr ⟨j.2.2,Finset.mem_univ _,by simp [← hx,← ha]⟩)
  rw [e]
  apply (Finset.sum_le_sum (fun j _ => b j)).trans
  simpa [s] using (show (s.card:ℝ) ≤ 3 from by exact_mod_cast
    (show s.card ≤ 3 from Finset.card_image_le))

theorem hop_forward (U : Config n) (μ : Fin 4) (i : Slot n) :
    ∑ j, ‖shift U μ i j‖ ≤ 3 := by
  refine sparse_three _ _ (advance i.1 μ) i.2.1 ?_ (shift_entry U μ i)
  intro j h
  by_cases a : j.1 = advance i.1 μ ∧ i.2.1 = j.2.1
  · exact ⟨a.1,a.2.symm⟩
  · simp [shift,a] at h

theorem hop_backward (U : Config n) (μ : Fin 4) (i : Slot n) :
    ∑ j, ‖star (shift U μ) i j‖ ≤ 3 := by
  refine sparse_three _ _ (retreat i.1 μ) i.2.1 ?_ ?_
  · intro j h
    by_cases a : i.1 = advance j.1 μ ∧ j.2.1 = i.2.1
    · exact ⟨by rw [a.1,retreat_advance],a.2⟩
    · simp [Matrix.star_eq_conjTranspose,shift,a] at h
  · intro j
    simpa [Matrix.star_eq_conjTranspose] using (shift_entry U μ j i)

#print axioms BoundaryWords.shift_entry
#print axioms BoundaryWords.sparse_three
#print axioms BoundaryWords.hop_forward
#print axioms BoundaryWords.hop_backward

end BoundaryWords
end
