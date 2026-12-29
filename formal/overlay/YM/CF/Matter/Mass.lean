import YM.CF.Matter.Pair
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The center, and the invariant mass term

For SU(5) with `10 ⊕ 5̄` the center of the gauge group acts on matter by phases
that forbid every bilinear mass term. The center of `SU(2)` acts trivially on the
adjoint, so this argument is not available here. The invariant bilinears are
exactly the multiples of one form, the gluino mass term. Excluding that term needs
the fermion-number phase, which is not a gauge transformation. -/
--@upstream 5 11
/-- The generator of the center, a primitive square root of unity. -/
def z : ℂ := -1
lemma z_prim : IsPrimitiveRoot z 2 := IsPrimitiveRoot.neg_one 0 (by decide)
lemma z_n : ‖z‖ = 1 := by simp [z]
lemma z_uu : z*star z=1 := by simp [z]
lemma z_star : star z = z := by simp [z]

/-- The nontrivial central element `-1`. -/
--@upstream 23 29
  ⟨U,(show A.det=1 from by simp [A,F,z])⟩

/-- The adjoint has charge zero under the center. -/
def charge (_ : Slot) : ℕ := 0
/-- The center acts trivially on the adjoint. -/
lemma central_matter : matter central=1 := by
  apply Subtype.ext
  change triple (diagonal fun _ => z)=1
  rw [← triple_one]; unfold triple; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [each,z]
lemma by_charge : (matter central).val = Matrix.diagonal (fun i => z^(charge i)) := by
  rw [central_matter]; simp [charge]

/-- The invariant mass term. -/
def massForm : Op Slot := (1:Op (Fin 1)) ⊗ₖ Pair.pairing
lemma mass_invariant (U : E) : (matter U).val*massForm*(matter U).valᵀ=massForm := by
  simp only [massForm,matter_matrix,triple,← kroneckerMap_transpose, transpose_one, op_kron_mul,mul_one]
  rw [Pair.pairing_cong,fund_det,one_pow,one_smul]
end YM.CF.SU
