import ChargeLimit.ShellMarked

/-! The two centered equations on any separated word, controlled
by finitely many scalar readings of the same massless measure. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Separated
open Finite (MatrixZ letters)
open Center (undo ext product selectPart read)
open Cross (Small Far linkCost spinCost)
open Tail (ray)
open ScalarMass (Priced cost)
variable {N : ℕ+} {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k m : ℕ}
  {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

def linkBill (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (α : Fin 4) := ScalarMass.cost N β κ (k+1) * L α Z l

def spinBill (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (α : Fin 4) := ScalarMass.cost N β κ k * S α β Z l

theorem rows (Z : MatrixZ) (l : Fin k → Paper.Field) (β : ℝ) (hc : IsCutoff κ)
    (hf : Far x y m) (hm : 0 < m) (α : Fin 4) :
    Small β κ (product (ext Z l y) (Center.link β hc x α))
      (linkBill N β κ Z l α * ray m) ∧
    Small β κ (product (ext Z l y) (Center.spin β x α))
      (spinBill N β κ Z l α * ray m) := by
  obtain ⟨hl,hs⟩ := Center.two_rows Z l (hf.away hm) β hc α
  refine ⟨⟨hl.left,?_⟩,⟨hs.left,?_⟩⟩
  · unfold Center.product
    rw [hl.eq,norm_neg,linkBill,mul_assoc]
    exact ScalarMass.normalized hc (mul_nonneg (L_nonneg α Z l) (Tail.ray_pos m).le)
      (fun _ hu => link Z l hc hu hf α)
  unfold Center.product
  rw [hs.eq,norm_neg,spinBill,mul_assoc]
  exact ScalarMass.normalized hc (mul_nonneg (S_nonneg α β Z l) (Tail.ray_pos m).le)
    (fun _ hu => spin Z l hc hu hf α)

theorem charged (hw : Finite.IndexWindow N κ) (he : ∀ j, Finite.EigenRow Z (l j))
    (hy : Function.Injective y) (β : ℝ) (hc : IsCutoff κ) (hf : Far x y m)
    (hm : 0 < m) (α : Fin 4) (u : Bool) :
    Small β κ (product (ext Z l y) (selectPart u (Center.link β hc x α)))
      (linkBill N β κ Z l α * ray m) ∧
    Small β κ (product (ext Z l y) (selectPart u (Center.spin β x α)))
      (spinBill N β κ Z l α * ray m) := by
  obtain ⟨hl,hs⟩ := rows Z l β hc hf hm α
  exact ⟨Cross.project hl hw he hy (Center.odd_link β hc x α) u,
    Cross.project hs hw he hy (Center.odd_spin β x α) u⟩

end ChargeLimit.Separated
