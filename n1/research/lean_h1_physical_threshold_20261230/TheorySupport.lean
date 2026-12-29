import GapOfTheory
import ProbeOutput

/-!
# Translate the mass support statement at a specified threshold

This retains the same d in the original test-function formulation
and the joint-support formulation.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

open MeasureTheory

theorem spectrum_of_word (M : Model T) {d : ℝ} (hd : 0 < d) (word : M.Z.wordDecay d) :
    T.U.SpectrumIn (gapped d) := by
  obtain ⟨gi, gl, gs⟩ := WardProof.GroupFacts
  have hμ := WardProof.Goal.gapped_null M.toBase ((M.Z.word_iff_mass hd).mp word)
  let K := M.K
  let c : T.U.BorelCalculus := ⟨K.read, K.μ, K.finite, K.support, K.one, K.add, K.smul,
    K.mul, K.star, K.bound, K.measure, K.square, K.trans⟩
  intro f hf v
  have a : Band.smear T.U f v = 0 := by
    rw [CalculusLaws.smear_read c, CalculusLaws.read_eq_zero c (CalculusLaws.symbol_bdd f), ae_iff]
    refine measure_mono_null (t := (gapped d)ᶜ) (fun p hp hg => ?_) (hμ v)
    exact Set.disjoint_left.mp hf (subset_tsupport _ hp) hg
  exact a

#print axioms GoT.Physical.spectrum_of_word
end GoT.Physical
