import D4Bridge.DiagonalHeat

/-! Each fixed-scale two-sided kernel bound implies the same diagonal bound on the exterior span. The reverse implication costs at most two and preserves the order. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable {U : ℝ → H →L[ℂ] H} {f : H → H → ℕ → ℂ} {m : ℕ} {b : ℝ}


theorem diagonal_energy (h : bufferReading J U f) (hb : 0 ≤ b)
    (test : diagonalAt Z m b f) : energyAt Z m (2*b) f := by
  apply (h.criterion Z m (2*b)).mpr
  intro n
  exact diagonal_cut h hb test (e := 1+(n:ℝ)) (by positivity)

theorem energy_diagonal (h : bufferReading J U f)
    (test : energyAt Z m b f) : diagonalAt Z m b f := by
  obtain ⟨D,hD,hr⟩ := (CoherentSlice.kernel_iff h.1).mp ((h.criterion Z m b).mp test)
  obtain ⟨_,A,ha⟩ := h
  intro u _
  have he := tendsto_nhds_unique (ha u u).2 (heat_restore hr u u)
  rw [heat_entry] at he
  refine ⟨_,(ha u u).1,?_⟩
  rw [he]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hD _) (norm_nonneg _)).trans
      (le_of_eq (by ring)))

#print axioms XuGap.NativeSchwartz.diagonal_energy
#print axioms XuGap.NativeSchwartz.energy_diagonal
end XuGap.NativeSchwartz
