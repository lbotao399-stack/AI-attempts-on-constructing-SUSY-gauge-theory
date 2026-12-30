import GoT.Proof.BorelCalculus
import GoT.Lib.Band

/-!
# A single bounded symbol for opposite character expansions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open BorelCalculus

def cut (x p : E4) : ℂ := if 0 < p 0 then character x p else 1

theorem bdd (x : E4) : BddSymbol (cut x) := by
  refine ⟨?_,1,fun p => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const
      (show Measurable (fun p : E4 => p 0) by fun_prop)) (character_bdd x).1 measurable_const
  · unfold cut
    split <;> simp [character_norm]

theorem positive (x : E4) {p : E4} (h : p ∈ forwardCone) :
    cut x p = character x p := by
  unfold cut
  split
  · rfl
  next e =>
    have j : p = 0 := by
      ext μ
      exact abs_nonpos_iff.mp ((Band.abs_le_of_cone h μ).trans (le_of_not_gt e))
    simp [j,character]

theorem negative (x : E4) {p : E4} (h : p ∈ forwardCone) :
    cut x (-p) = character 0 p := by
  rw [cut,character_zero,PiLp.neg_apply,if_neg (not_lt.mpr (neg_nonpos.mpr h.1))]

#print axioms LocalCommutant.cut
#print axioms LocalCommutant.bdd
#print axioms LocalCommutant.positive
#print axioms LocalCommutant.negative
end LocalCommutant
