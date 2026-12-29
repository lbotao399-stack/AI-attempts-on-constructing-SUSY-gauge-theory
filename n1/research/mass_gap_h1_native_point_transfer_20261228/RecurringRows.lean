import D4Bridge.ExteriorRow

/-! For each finite row and tolerance it suffices to find arbitrarily late windows. There is no shared subsequence requirement. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable {U : ℝ → H →L[ℂ] H} {f : H → H → ℕ → ℂ} {m : ℕ} {b : ℝ}


def finiteRowsAt (Z : ContinuumSector J Λ ι) (m : ℕ) (b : ℝ)
    (f : H → H → ℕ → ℂ) : Prop :=
  ∀ w : ExteriorRow Z, ∀ ε : ℝ, 0 < ε →
    ∃ᶠ j in atTop, ‖rowTest w f j‖ ≤ b * rowGram w m + ε

theorem recurring_rows_iff (h : bufferReading J U f) :
    finiteRowsAt Z m b f ↔ diagonalAt Z m b f := by
  obtain ⟨_,A,hA⟩ := h
  constructor
  · intro test u hu
    obtain ⟨w,rfl⟩ := (row_span Z u).mp hu
    refine ⟨_,(hA _ _).1,?_⟩
    rw [← row_gram]
    by_contra! hbad
    have e := sub_pos.mpr hbad
    have hb := le_of_tendsto_of_frequently (row_limit w (fun u v => (hA u v).1)).norm
      (test w _ (half_pos e))
    linarith
  intro test w ε hε
  obtain ⟨z,hz,hb⟩ := test _ ((row_span Z _).mpr ⟨w,rfl⟩)
  rw [← row_gram,tendsto_nhds_unique hz (hA _ _).1] at hb
  have hlim := (row_limit w (fun u v => (hA u v).1)).norm
  exact (hlim.eventually (gt_mem_nhds (lt_add_of_le_of_pos hb hε))).frequently.mono
    fun _ hh => le_of_lt hh

#print axioms XuGap.NativeSchwartz.finiteRowsAt
#print axioms XuGap.NativeSchwartz.recurring_rows_iff
end XuGap.NativeSchwartz
