import TheoryFloor
import TheoryExcited

/-!
# Variational rates coincide with the closed spectral cuts

The first implication uses only cuts strictly below the proposed bound.
Absence of positive energy atoms restores the endpoint.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem step_of_floor (h : SYM T) (M : Model T) {d : ℝ}
    (lower : EnergyFloor T d) : ‖M.J.buffer - M.J.cut 0‖ ≤ Real.exp (-d) := by
  have small : ‖M.J.buffer - M.J.cut 0‖ ≤ 1 := by
    simpa using M.J.buffer_of_flat_cut (e := 0) rfl
  by_contra! bad
  have pos := excited h M.toBase
  have a := Real.log_lt_log (Real.exp_pos _) bad
  rw [Real.log_exp] at a
  obtain ⟨e, he, hed⟩ := exists_between (neg_lt.mp a)
  have he' : 0 ≤ e := (neg_nonneg.mpr (Real.log_nonpos pos.le small)).trans he.le
  have b := M.J.buffer_of_flat_cut (flat_below_floor h M he' hed lower)
  have r := Real.log_le_log pos b
  rw [Real.log_exp] at r
  linarith

theorem floor_iff_word (h : SYM T) (M : Model T) {d : ℝ} (hd : 0 < d) :
    EnergyFloor T d ↔ M.Z.wordDecay d := by
  obtain ⟨gi, gl, gs⟩ := WardProof.GroupFacts
  exact ⟨fun l => (M.Z.word_iff_step hd).mpr (step_of_floor h M l),
    fun w => floor_of_flat h M.toBase hd.le ((M.Z.word_iff_flat hd).mp w)⟩

theorem step_lt_one (h : SYM T) (M : Model T) : ‖M.J.buffer - M.J.cut 0‖ < 1 := by
  obtain ⟨d, hd, _, lower⟩ := GoT.gapOfTheory T h
  exact (step_of_floor h M lower).trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))

#print axioms GoT.Physical.step_of_floor
#print axioms GoT.Physical.floor_iff_word
#print axioms GoT.Physical.step_lt_one
end GoT.Physical
