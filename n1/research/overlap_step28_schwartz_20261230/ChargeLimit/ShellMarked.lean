import ChargeLimit.ShellPrice

/-! All field-dependent cross contractions now take the form needed
by the finite scalar-moment theorem. No comparison parameter remains. -/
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

def L (α : Fin 4) (Z : MatrixZ) (l : Fin k → Paper.Field) :=
  linkCost α k 1 * Minor.total Z l

def S (α : Fin 4) (β : ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field) :=
  spinCost α k β 1 * Minor.total Z l

lemma L_nonneg (α : Fin 4) (Z : MatrixZ) (l : Fin k → Paper.Field) :
    0 ≤ L α Z l :=
  mul_nonneg (Cross.linkCost_nonneg _ _ zero_lt_one) (Minor.total_nonneg _ _)

lemma S_nonneg (α : Fin 4) (β : ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field) :
    0 ≤ S α β Z l :=
  mul_nonneg (Cross.spinCost_nonneg _ _ _ zero_lt_one) (Minor.total_nonneg _ _)

theorem link (Z : MatrixZ) (l : Fin k → Paper.Field)
    (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0) (hf : Far x y m) (α : Fin 4) :
    Priced (k+1) (undo N (Center.linkCross x α U (ext Z l y U))) (L α Z l * ray m) := by
  intro t ht
  have hp := (inv_pos.mpr ht.1).le
  have h := Cross.link (Cross.words ht.1 hc hu Z l y) (MassBound.bill_nonneg hp Z l)
    (Cross.hit_nonneg k ht.1) hp (w:=wilsonFamily N β hc) hu hf α
  refine h.mono ?_
  have he := pay (d:=1) (B:=linkCost α k 1) (by rw [pow_one]; exact link_price α k ht)
    (Cross.linkCost_nonneg α k ht.1) ht Z l m
  refine le_trans (le_of_eq ?_) he
  rw [mul_assoc (Cross.linkFactor α * ray m),Cross.reduce_price k _ ht.1,linkCost]
  ring

theorem spin (Z : MatrixZ) (l : Fin k → Paper.Field)
    (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0) (hf : Far x y m) (α : Fin 4) :
    Priced k (undo N (Center.spinCross β x α U (ext Z l y U))) (S α β Z l * ray m) := by
  intro t ht
  have hp := (inv_pos.mpr ht.1).le
  have h := Cross.spin (Cross.words ht.1 hc hu Z l y) (MassBound.bill_nonneg hp Z l)
    (Cross.hit_nonneg k ht.1) hc hu hf α
  refine h.mono ?_
  have he := pay (d:=0) (B:=spinCost α k β 1) (by rw [pow_zero,one_mul]; exact spin_price α k β ht)
    (Cross.spinCost_nonneg α k β ht.1) ht Z l m
  refine le_trans (le_of_eq ?_) he
  unfold Cross.hit spinCost
  ring

end ChargeLimit.Separated
