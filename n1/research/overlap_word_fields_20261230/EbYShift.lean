import EbYClaim
import EbWGraph
import OsQuotient
import FdHeatCommute

/-! Positive shifts on the free word module and on its Hilbert image. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift
namespace SlabTransfer
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I} {E : I → T.U.smooth}
variable {B : T.U.BorelCalculus}

theorem shift_atom (C : ℝ≥0 → I → I) (t : ℝ≥0) (i : I) : shift C t (atom i) = atom (C t i) := by
  simp only [shift,atom,Finsupp.linearCombination_single,one_smul]

theorem shift_add (r : Retreat C) (s t : ℝ≥0) :
    shift C s * shift C t = shift C (s+t) := by
  apply LinearMap.ext
  intro x
  refine generate (P := fun x => (shift C s * shift C t) x = shift C (s+t) x) ?_ ?_ ?_ ?_ x
  · simp
  · intro a b h j
    rw [map_add,map_add,h,j]
  · intro c a h
    rw [map_smul,map_smul,h]
  · intro i
    rw [Module.End.mul_apply,shift_atom,shift_atom,shift_atom,r.1]

theorem shift_read (g : ShiftedWords B C E) {t : ℝ≥0} (h : 0 < t) (x : I →₀ ℂ) :
    WordEstimate.read E (shift C t x) =
      warm B (show 0 < (t : ℝ) from h) (WordEstimate.read E x) := by
  refine generate (P := fun x => WordEstimate.read E (shift C t x) =
      warm B (show 0 < (t : ℝ) from h) (WordEstimate.read E x)) ?_ ?_ ?_ ?_ x
  · simp
  · intro a b m n
    simp only [map_add,Submodule.coe_add,m,n]
  · intro c a m
    simp only [map_smul,Submodule.coe_smul_of_tower,m]
  · intro i
    rw [shift_atom,read_atom,read_atom]
    exact Subtype.ext (g t h i).symm

theorem contract (g : ShiftedWords B C E) {t : ℝ≥0} (h : 0 < t) (x : I →₀ ℂ) :
    size E (shift C t x) ≤ size E x := by
  unfold size
  rw [shift_read g h]
  exact ((B.read (heat t)).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    ((heat_semigroup B).1 t t.property).1 (norm_nonneg _)).trans_eq (one_mul _))

#print axioms SlabTransfer.shift_atom
#print axioms SlabTransfer.shift_add
#print axioms SlabTransfer.shift_read
#print axioms SlabTransfer.contract
end SlabTransfer
