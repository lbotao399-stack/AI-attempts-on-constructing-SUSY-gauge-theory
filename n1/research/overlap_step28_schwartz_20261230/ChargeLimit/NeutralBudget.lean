import ChargeLimit.NeutralAmount

/-! Pay for the equation coefficients after division by the
projective test normalization. No positivity of the divisor is needed. -/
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

open Separated (ward)

theorem budget (u v d : ℂ) (ha : 0 < t) (hb : 1 ≤ β)
    (_hc : IsCutoff κ) (_hw : IndexWindow N κ) (Z : MatrixZ)
    (l : Fin 1 → Paper.Field) (α : Fin 4) :
    ‖ward β t‖ * amount u v N β κ Z l α / ‖d‖ ≤
      4*t⁻¹ * Curvature.cost N β κ * Minor.total Z l *
        (‖u‖ / ‖d‖ * linkCost α 1 1 + ‖v‖ / ‖d‖ * Cross.spinCost α 1 1 1) := by
  have hp : 0 < β := lt_of_lt_of_le zero_lt_one hb
  have hs : S α β Z l = β * (Cross.spinCost α 1 1 1 * Minor.total Z l) := by
    unfold S Cross.spinCost
    rw [abs_one,abs_of_pos hp]
    ring
  have hl := mul_nonneg (norm_nonneg u) (mul_nonneg ((Curvature.cost_pos N β κ).le) (L_nonneg α Z l))
  rw [ward,norm_mul,norm_div,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hp,show ‖(4:ℂ)‖ = 4 by norm_num,amount,hs]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hl hb) le_rfl)
      (by positivity)) (norm_nonneg d)) (le_of_eq ?_)
  unfold L
  rw [div_eq_mul_inv 4 β]
  simp only [div_eq_mul_inv]
  field_simp [hp.ne']

end ChargeLimit.Neutral
