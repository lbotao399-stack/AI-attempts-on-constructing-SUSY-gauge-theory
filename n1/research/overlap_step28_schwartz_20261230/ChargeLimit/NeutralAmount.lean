import ChargeLimit.NeutralProjected
import ChargeLimit.ShellBudget

/-! A single finite constant for the centered internal response.
Keep both coefficients complex and the external strength arbitrary. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

open Center (product ext read selectPart)
open ScalarMass (Priced)
open Cross (Far Small linkCost)
open Separated (L S L_nonneg S_nonneg)
open Tail (ray)
variable {t : ℝ} {Z : MatrixZ} {l : Fin 1 → Paper.Field} {y : Fin 1 → Lattice N}
  {x : Lattice N} {m : ℕ}

open Separated (ward response)
def amount (u v : ℂ) (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) (Z : MatrixZ)
    (l : Fin 1 → Paper.Field) (α : Fin 4) :=
  ‖u‖ * (Curvature.cost N β κ * L α Z l) + ‖v‖ * (Curvature.cost N β κ * S α β Z l)

lemma amount_nonneg (u v : ℂ) (β : ℝ) (_hc : IsCutoff κ) (_hw : IndexWindow N κ)
    (Z : MatrixZ) (l : Fin 1 → Paper.Field) (α : Fin 4) :
    0 ≤ amount u v N β κ Z l α := by
  have h := (Curvature.cost_pos N β κ).le
  exact add_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg h (L_nonneg _ _ _)))
    (mul_nonneg (norm_nonneg _) (mul_nonneg h (S_nonneg _ _ _ _)))

theorem bound (hz : Finite.Graded Z) (hl : (l 0).fermionic) (u v : ℂ)
    (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) (hf : Far x y m)
    (hm : 0 < m) (α : Fin 4) (e : Option Bool) :
    Small β κ (product (ext Z l y) (response u v e β hc x α))
      (amount u v N β κ Z l α * ray m) := by
  rw [amount,add_mul,mul_assoc ‖u‖,mul_assoc ‖v‖]
  obtain ⟨ha,hb⟩ := selected hz hl β hc hw hf hm α e
  exact Separated.combo u v ha hb

end ChargeLimit.Neutral
