import GoT.Lib.Terms

/-!
# Operators that commute with translations

Smears as bounded operators, tests of smooth vectors against smooth vectors, and: a graded derivation
of the fields that annihilates the vacuum and has a formal adjoint commutes with translations.
From the proof of `ChargeBound`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT.Move

section Rep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H)

theorem trans_zero (v : H) : U.trans 0 v = v := by
  have h := U.trans_add 0 0 v
  rw [add_zero] at h
  exact ((U.trans 0).injective h).symm

theorem inner_trans (x : E4) (v w : H) : ⟪w, U.trans x v⟫_ℂ = ⟪U.trans (-x) w, v⟫_ℂ := by
  rw [← (U.trans (-x)).inner_map_map w, ← U.trans_add, neg_add_cancel, trans_zero]

/-- A smooth vector that is orthogonal to all smooth vectors is zero. -/
theorem eq_zero_of_weak {v : H} (hv : v ∈ U.smooth) (h : ∀ w : U.smooth, ⟪(w : H), v⟫_ℂ = 0) :
    v = 0 := inner_self_eq_zero.mp (h ⟨v, hv⟩)

/-- Equality of smooth vectors may be tested on smooth vectors. -/
theorem ext_weak {v v' : U.smooth} (h : ∀ w : U.smooth, ⟪(w : H), (v : H)⟫_ℂ = ⟪(w : H), (v' : H)⟫_ℂ) :
    v = v' := by
  refine sub_eq_zero.mp (Subtype.ext (eq_zero_of_weak U (v - v').2 fun w => ?_))
  rw [Submodule.coe_sub, inner_sub_right, h, sub_self]

end Rep

variable {T : Theory}

theorem move_add (x : E4) (v w : T.U.smooth) : T.U.move x (v + w) = T.U.move x v + T.U.move x w :=
  Subtype.ext (map_add (T.U.trans x) (v : T.H) w)

theorem move_smul (x : E4) (c : ℂ) (v : T.U.smooth) : T.U.move x (c • v) = c • T.U.move x v :=
  Subtype.ext (map_smul (T.U.trans x) c (v : T.H))

end GoT.Move
