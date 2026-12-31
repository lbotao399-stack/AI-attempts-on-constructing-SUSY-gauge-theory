import ChargeLimit.CenterSplit
import ChargeLimit.CenterWords
import ChargeLimit.CenterCost

/-! Each centered equation has exactly the negative of its long-kernel
contacts as its physical reading. No gap estimate has been used here. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

open Finite (letters MatrixZ sites rawWord)
variable {k : ℕ} {y : Fin k → Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field}

structure Balance (β : ℝ) (c : SU2 → ℝ) (Y E : Mark N) : Prop where
  left : Valid β c Y
  right : Valid β c E
  eq : read β c Y = -read β c E

theorem two_rows (Z : MatrixZ) (l : Fin k → Paper.Field) (h : ∀ j, x ≠ y j)
    (β : ℝ) (hc : IsCutoff c) (α : Fin 4) :
    Balance β c (fun U => ext Z l y U * link β hc x α U)
      (fun U => linkCross x α U (ext Z l y U)) ∧
    Balance β c (fun U => ext Z l y U * spin β x α U)
      (fun U => spinCross β x α U (ext Z l y U)) := by
  have ha := LatticeWard.smooth_letters Z l y
  have he := of_tame (ext_tame Z l y)
  obtain ⟨p,q⟩ := Equation.separate Z l h β hc α
  constructor
  · have hi := (Equation.link_rule β hc ha x α).rhs
    obtain ⟨a,b,d⟩ := deletion hc
      (fun U hu => link_full β hc x α (letters Z l y U) hu (ext_remote Z l h U))
      hi p (link_cost he x α)
    exact ⟨a,b,d⟩
  have hi := (Equation.shift_rule β hc ha x α).rhs
  obtain ⟨a,b,d⟩ := deletion hc
    (fun U hu => spin_full β x α (letters Z l y U) ((wilsonFamily N β hc).regular U hu))
    hi q (spin_cost he β x α)
  exact ⟨a,b,d⟩

end ChargeLimit.Center
