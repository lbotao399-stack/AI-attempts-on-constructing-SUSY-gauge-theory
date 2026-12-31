import ChargeLimit.FreeGramSource
import ChargeLimit.FreeGramSwap

/-! Source splitting before integration. The partner is on the right as in the deletion estimate. Only integrability of the two products is required. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

open LatticeWard (Observable pair Readable expect_sub expect_scale)

abbrev Mark (F : Flow) := ∀ x : Stage, Observable (F.grid.N x)

def direct (F : Flow) (g : Test) (α : Fin 4) : Mark F :=
  fun x => insertion (F.grid.a x) (F.slot x) g (word (unitSpin α))

def partner (F : Flow) (g : Test) (α : Fin 4) : Mark F :=
  fun x => insertion (F.grid.a x) (F.dual x) (reflect g) (mirrorRow (unitSpin α))

def readMark (g : Test) (α : Fin 4) (B : Mark F) (x : Stage) :=
  pair (F.grid.β x) F.grid.c (B x) (partner F g α x)

def finite (g : Test) (α : Fin 4) (B : Mark F) (x : Stage) :=
  Readable (F.grid.β x) F.grid.c (fun U => B x U * partner F g α x U)

variable {B R : Mark F} {y : Stage → ℂ}

structure Split (g : Test) (α : Fin 4) (y : Stage → ℂ) (B R : Mark F) : Prop where
  integrals : ∀ᶠ x in nested, finite g α B x ∧ finite g α R x
  identity : ∀ᶠ x in nested, ∀ U, B x U - R x U = y x • direct F g α x U

lemma Split.scalar (h : Split g α y B R) :
    ∀ᶠ x in nested,
      -readMark g α B x = y x * F.rawPair g α x + -readMark g α R x := by
  filter_upwards [h.integrals,h.identity] with x hi he
  have e := expect_sub hi.1 hi.2
  have hr : (fun U => B x U * partner F g α x U - R x U * partner F g α x U) =
      fun U => y x • (direct F g α x U * partner F g α x U) := by
    funext U
    rw [← sub_mul,he,smul_mul_assoc]
  rw [hr,expect_scale] at e
  change y x * pair (F.grid.β x) F.grid.c (direct F g α x) (partner F g α x) =
    readMark g α B x - readMark g α R x at e
  have eh : pair (F.grid.β x) F.grid.c (direct F g α x) (partner F g α x) =
      -F.rawPair g α x := swap _ _ _ _ _ _ _ _
  rw [eh,mul_neg,neg_eq_iff_eq_neg] at e
  rw [e]
  abel

end ChargeLimit.FreeGram
