import ChargeLimit.OperatorPairing

/-! Operators on the common dense domain of word classes.
The chosen linear section disappears from all evaluations
as soon as the formal pairing is verified. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}

namespace Carrier
variable (C : Carrier G)

def domain : Submodule ℂ C.H := C.eval.range
def vector : D →ₗ[ℂ] C.domain := C.eval.rangeRestrict
def lift : C.domain →ₗ[ℂ] D :=
  (C.eval.rangeRestrict.exists_rightInverse_of_surjective C.eval.range_rangeRestrict).choose

lemma vector_val (x : D) : (C.vector x : C.H) = C.eval x := rfl
lemma total : Dense (C.domain : Set C.H) := C.words.total

lemma lift_back (v : C.domain) : C.vector (C.lift v) = v :=
  DFunLike.congr_fun
    (C.eval.rangeRestrict.exists_rightInverse_of_surjective C.eval.range_rangeRestrict).choose_spec v

lemma eval_back (v : C.domain) : C.eval (C.lift v) = (v : C.H) :=
  congrArg Subtype.val (C.lift_back v)

def act (A : D →ₗ[ℂ] D) : Module.End ℂ C.domain := C.vector.comp (A.comp C.lift)
def field (A : D →ₗ[ℂ] D) : C.domain →ₗ[ℂ] C.H := C.domain.subtype.comp (C.act A)
def op (A : D →ₗ[ℂ] D) := operator (C.field A)

lemma as_field (A : D →ₗ[ℂ] D) (v : C.domain) :
    C.field A v = C.eval (A (C.lift v)) := rfl

end Carrier

namespace Paired
variable (h : Paired G S A B) (w : ShiftLaw G S) (C : Carrier G)
include h w C

theorem act (x : D) : C.act A (C.vector x) = C.vector (A x) :=
  Subtype.ext (h.compatible w C (C.eval_back (C.vector x)))

theorem field (x : D) : C.field A (C.vector x) = C.eval (A x) :=
  congrArg Subtype.val (h.act w C x)

theorem adjoint (u v : C.domain) :
    ⟪C.field B u,(v:C.H)⟫_ℂ = ⟪(u:C.H),C.field A v⟫_ℂ := by
  rw [C.as_field,C.as_field,← C.eval_back u,← C.eval_back v,C.form,C.form,h.zero w C]

lemma closable : (C.op A).IsClosable :=
  (ChargeLimit.closable C.total (h.adjoint w C)).2.2.1

end Paired
end ChargeLimit.Heat
