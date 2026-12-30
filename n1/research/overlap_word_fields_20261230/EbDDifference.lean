import EbDClaim
import FdHeatDeriv
import EbWSums
import EbWGraph

/-! The forward difference is a concrete two-word combination. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
namespace WordShift
variable {T : Theory} {I : Type}

def diffWord (C : ℝ≥0 → I → I) (t : ℝ≥0) (i : I) : I →₀ ℂ :=
  atom i + ((t : ℝ) : ℂ)⁻¹ • (atom i - atom (C t i))

theorem diff_entry (C : ℝ≥0 → I → I) (K : I → I → ℂ) (t : ℝ≥0) (i j : I) :
    form K (diffWord C t j) (atom i) - form K (atom j) (diffWord C t i) =
      ((t : ℝ) : ℂ)⁻¹ * (K j (C t i) - K (C t j) i) := by
  simp only [diffWord,add_left,add_right,smul_left,smul_right,WordEstimate.sub_left,
    WordEstimate.sub_right,on_atoms,map_inv₀,Complex.conj_ofReal]
  ring

theorem diff_read {C : ℝ≥0 → I → I} {E : I → T.U.smooth} {B : T.U.BorelCalculus}
    (s : ShiftedWords B C E) (i : I) {t : ℝ≥0} (h : 0 < t) :
    WordEstimate.read E (diffWord C t i) =
      E i + ((t : ℝ) : ℂ)⁻¹ • (E i - warm B (show 0 < (t : ℝ) from h) (E i)) := by
  have e : E (C t i) = warm B (show 0 < (t : ℝ) from h) (E i) := Subtype.ext (s t h i).symm
  rw [diffWord,map_add,map_smul,map_sub,read_atom,read_atom,e]

#print axioms WordShift.diffWord
#print axioms WordShift.diff_entry
#print axioms WordShift.diff_read
end WordShift
