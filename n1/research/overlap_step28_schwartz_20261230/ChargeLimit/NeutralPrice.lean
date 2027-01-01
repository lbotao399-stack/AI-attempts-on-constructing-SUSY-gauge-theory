import ChargeLimit.ShellMarked

/-! The graded external strength costs only one linear insertion.
The link error therefore needs a one-pair comparison. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

open Center (product ext read selectPart)
open ScalarMass (Priced)
open Cross (Far Small linkCost)
open Separated (L S L_nonneg S_nonneg)
open Tail (ray)
variable {t : ℝ} {Z : MatrixZ} {l : Fin 1 → Paper.Field} {y : Fin 1 → Lattice N}
  {x : Lattice N} {m : ℕ}

theorem linear (hz : Finite.Graded Z) (hl : (l 0).fermionic) (ρ : ℝ) :
    MassBound.bill ρ Z l = ρ * Minor.total Z l := by
  rw [MassBound.bill,Minor.total,Fin.prod_univ_one,Fin.prod_univ_one,MassBound.row,
    Minor.budget,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  cases m with
  | bilinear u =>
    have h := hz (l 0) (.bilinear u) (fun h => h.mp hl)
    simp [h]
  | strength i j α =>
    rw [MassBound.price,Minor.cost]
    split <;> ring

lemma price (α : Fin 4) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    linkCost α 1 t ≤ t⁻¹ * linkCost α 1 1 := by
  have hp := ht.2.trans ((one_le_inv₀ ht.1).mpr ht.2)
  rw [linkCost,linkCost,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Cross.linkFactor_nonneg _)
  norm_num
  linarith

theorem link (hz : Finite.Graded Z) (hl : (l 0).fermionic) (hc : IsCutoff κ)
    (hu : wilsonWeight β κ U ≠ 0) (hf : Far x y m) (α : Fin 4) :
    Priced 1 (undo N (Center.linkCross x α U (ext Z l y U))) (L α Z l * ray m) := by
  intro t ht
  have hp := (inv_pos.mpr ht.1).le
  have h := Cross.link (Cross.words ht.1 hc hu Z l y) (MassBound.bill_nonneg hp Z l)
    (Cross.hit_nonneg 1 ht.1) hp (w:=wilsonFamily N β hc) hu hf α
  refine h.mono ?_
  rw [mul_assoc (Cross.linkFactor α * ray m),Cross.reduce_price 1 _ ht.1,
    linear hz hl,pow_one]
  have he := mul_le_mul_of_nonneg_right (price α ht)
    (mul_nonneg (Tail.ray_pos m).le (mul_nonneg hp (Minor.total_nonneg Z l)))
  unfold L
  unfold linkCost at he ⊢
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

end ChargeLimit.Neutral
