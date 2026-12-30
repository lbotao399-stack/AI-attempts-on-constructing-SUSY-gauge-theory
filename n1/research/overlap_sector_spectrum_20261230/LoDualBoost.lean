import LoTestDerivative

/-!
# The boost derivative needed in a scalar test belongs to its first argument
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzFirst
namespace LorentzScalar
variable {T : Theory} {v q : T.H}

theorem dual (h : HasDerivAt (fun s : ℝ => T.U.lor (boost s) v) q 0)
    (a : T.H) (y : ℝ) :
    HasDerivAt (fun s => ⟪T.U.lor (boost y) v,T.U.lor (boost s) a⟫_ℂ)
      (-⟪T.U.lor (boost y) q,a⟫_ℂ) 0 := by
  have k : HasDerivAt (fun s => ⟪v,T.U.lor (boost (-s)) a⟫_ℂ)
      ⟪T.U.lor (boost y) q,a⟫_ℂ (y-0) := by
    rw [sub_zero]
    exact test_derivative h a y
  have e := k.scomp (h := fun s : ℝ => y-s) 0 ((hasDerivAt_id' (0:ℝ)).const_sub y)
  rw [neg_smul,one_smul] at e
  apply e.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  dsimp only [Function.comp_apply]
  rw [move_inner,neg_sub,sub_eq_add_neg,add_comm s,boost_add,map_mul]
  rfl

#print axioms LorentzScalar.dual
end LorentzScalar
