import ChargeLimit.ShellRotate

/-! The projection bound for arbitrary mixtures, including
ungraded external matrices, at distinct sites in the index window. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Separated
open Finite (MatrixZ letters)
open Center (undo ext product selectPart read)
open Cross (Small Far linkCost spinCost)
open Tail (ray)
open ScalarMass (Priced)
variable {N : ℕ+} {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k m : ℕ}
  {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

open Center (coefficient odd phase part)
open Contact (turn weighted)
open Finite (IndexWindow)
open Equation (Mark)
variable {X Y : Grassmann N} {A B : Mark N} {b : ℝ}

theorem mixed (hw : IndexWindow N κ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (hy : Function.Injective y) (β : ℝ) (hc : IsCutoff κ) (hf : Far x y m)
    (hm : 0 < m) (α : Fin 4) (u : Bool) :
    Small β κ (product (ext Z l y) (selectPart u (Center.link β hc x α)))
      (linkBill N β κ Z l α * ray m) ∧
    Small β κ (product (ext Z l y) (selectPart u (Center.spin β x α)))
      (spinBill N β κ Z l α * ray m) := by
  obtain ⟨hl,hs⟩ := rows Z l β hc hf hm α
  obtain ⟨hl',hs'⟩ := rows (Finite.rotate Z) l β hc hf hm α
  rw [linkBill,L,rotate_total] at hl'
  rw [spinBill,S,rotate_total] at hs'
  exact ⟨project hw hy (Center.odd_link β hc x α) hl hl' u,
    project hw hy (Center.odd_spin β x α) hs hs' u⟩

end ChargeLimit.Separated
