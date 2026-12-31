import ChargeLimit.ShellCharged

/-! The actual internal response with optional axial projection.
The bill is common to both orientations of the projected charge. -/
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

def Permitted (N : ℕ+) (κ : SU2 → ℝ) :
    Option Bool → Prop
  | none => True
  | some _ => Finite.IndexWindow N κ

def choose (e : Option Bool) (A : Equation.Mark N) :=
  match e with
  | none => A
  | some f => selectPart f A

def response (u v : ℂ) (e : Option Bool) (β : ℝ) (hc : IsCutoff κ)
    (x : Lattice N) (α : Fin 4) :=
  Equation.mix u v (choose e (Center.link β hc x α)) (choose e (Center.spin β x α))

def amount (u v : ℂ) (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (α : Fin 4) :=
  ‖u‖ * linkBill N β κ Z l α + ‖v‖ * spinBill N β κ Z l α

lemma amount_nonneg (u v : ℂ) (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (α : Fin 4) : 0 ≤ amount u v N β κ Z l α :=
  add_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (ScalarMass.cost_nonneg _ _ hc _)
    (L_nonneg _ _ _))) (mul_nonneg (norm_nonneg _) (mul_nonneg
      (ScalarMass.cost_nonneg _ _ hc _) (S_nonneg _ _ _ _)))

theorem bound (u v : ℂ) (e : Option Bool) (β : ℝ) (hc : IsCutoff κ)
    (hp : Permitted N κ e) (hy : Function.Injective y)
    (hf : Far x y m) (hm : 0 < m) (α : Fin 4) :
    Small β κ (product (ext Z l y) (response u v e β hc x α))
      (amount u v N β κ Z l α * ray m) := by
  rw [amount,add_mul,mul_assoc,mul_assoc]
  cases e with
  | none =>
    obtain ⟨hl,hs⟩ := rows Z l β hc hf hm α
    exact combo u v hl hs
  | some f =>
    obtain ⟨hl,hs⟩ := mixed hp Z l hy β hc hf hm α f
    exact combo u v hl hs

end ChargeLimit.Separated
