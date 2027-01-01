import ChargeLimit.NeutralPrice
import ChargeLimit.NeutralRows
import ChargeLimit.NeutralBound

/-! Both finite centered errors with a graded external strength.
All scalar prices are restricted to zero index. -/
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

theorem rows (hz : Finite.Graded Z) (hl : (l 0).fermionic)
    (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) (hf : Far x y m)
    (hm : 0 < m) (α : Fin 4) :
    Small β κ (product (ext Z l y) (Center.link β hc x α))
      (cost N β κ * L α Z l * ray m) ∧
    Small β κ (product (ext Z l y) (Center.spin β x α))
      (cost N β κ * S α β Z l * ray m) := by
  obtain ⟨ha,hb⟩ := Center.two_rows Z l (hf.away hm) β hc α
  have hd (U : GaugeField (N*2)) := degrees (external hz hl y U) β x α U
  refine ⟨⟨ha.left,?_⟩,⟨hb.left,?_⟩⟩
  · unfold Center.product
    rw [ha.eq,norm_neg,mul_assoc]
    exact normalized hc hw (mul_nonneg (L_nonneg α Z l) (Tail.ray_pos m).le)
      (fun _ hu => link hz hl hc hu hf α) (fun U => (hd U).1)
  unfold Center.product
  rw [hb.eq,norm_neg,mul_assoc]
  exact normalized hc hw (mul_nonneg (S_nonneg α β Z l) (Tail.ray_pos m).le)
    (fun _ hu => Separated.spin Z l hc hu hf α) (fun U => (hd U).2)

end ChargeLimit.Neutral
