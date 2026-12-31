import ChargeLimit.CenterSelect
import ChargeLimit.CenterOdd
import ChargeLimit.CenterDeletion

/-! The actual two centered equations, projected to either odd
charge, have no remainder other than the selected long-link contacts. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

open Finite (letters MatrixZ sites rawWord)
variable {k : ℕ} {y : Fin k → Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field}

open Finite (IndexWindow EigenRow)

def active (l : Fin k → Paper.Field) (u : Bool) : Prop :=
  (∏ j, Finite.phase (l j)) * phase u = 1

instance (l : Fin k → Paper.Field) (u : Bool) : Decidable (active l u) :=
  inferInstanceAs (Decidable ((∏ j, Finite.phase (l j)) * phase u = 1))

theorem charged (hw : IndexWindow N c) (he : ∀ j, EigenRow Z (l j))
    (hy : Function.Injective y) (h : ∀ j, x ≠ y j)
    (β : ℝ) (hc : IsCutoff c) (α : Fin 4) (u : Bool) :
    read β c (product (ext Z l y) (selectPart u (link β hc x α))) =
      (if active l u then -read β c (fun U => linkCross x α U (ext Z l y U)) else 0) ∧
    read β c (product (ext Z l y) (selectPart u (spin β x α))) =
      (if active l u then -read β c (fun U => spinCross β x α U (ext Z l y U)) else 0) := by
  obtain ⟨a,b⟩ := two_rows Z l h β hc α
  rw [read_select hw β he hy u (odd_link β hc x α),
    read_select hw β he hy u (odd_spin β x α)]
  unfold product active
  rw [a.eq,b.eq]
  exact ⟨rfl,rfl⟩

end ChargeLimit.Center
