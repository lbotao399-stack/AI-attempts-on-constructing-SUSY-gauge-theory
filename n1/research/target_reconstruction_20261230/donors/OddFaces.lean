import GoT.Lib.Deriv

/-!
# Spacelike separation persists for opposite cone translations
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

open GoT GoT.Theory

namespace OddLocal

variable {T : Theory}

open GoT.Deriv Set

theorem translate_support (f : Test) (x z : E4) (h : x ∈ tsupport (tr z f)) :
    x-z ∈ tsupport f := by
  have a : Function.support (⇑(tr z f)) ⊆ (fun y : E4 => y-z) ⁻¹' tsupport f := by
    intro y hy
    apply subset_tsupport
    simpa using hy
  exact closure_minimal a ((isClosed_tsupport f).preimage (continuous_id.sub continuous_const)) h

theorem compact_tr (f : Test) (c : HasCompactSupport f) (z : E4) :
    HasCompactSupport (tr z f) := by
  have e : tsupport (tr z f) ⊆ (fun x => x+z) '' tsupport f :=
    fun x hx => ⟨x-z,translate_support f x z hx,sub_add_cancel _ _⟩
  exact (IsCompact.image c (continuous_id.add continuous_const)).of_isClosed_subset
    (isClosed_tsupport _) e

end OddLocal
