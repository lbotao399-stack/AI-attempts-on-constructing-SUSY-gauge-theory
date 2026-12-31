import ChargeLimit.CrossRows
import ChargeLimit.ScalarLetters

/-! Remove the mass parameter from the two response costs.
The odd link root requires at most one additional pair. -/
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

lemma spin_price (α : Fin 4) (k : ℕ) (β : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    spinCost α k β t ≤ spinCost α k β 1 :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    (mul_nonneg (Cross.spinFactor_nonneg α) (abs_nonneg β))

lemma link_price (α : Fin 4) (k : ℕ) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    linkCost α k t ≤ (t⁻¹)^2 * linkCost α k 1 := by
  have hh := (one_le_inv₀ ht.1).mpr ht.2
  have hi : t⁻¹ ≤ (t⁻¹)^2 := le_self_pow₀ hh (by decide)
  have hv := ht.2.trans (hh.trans hi)
  rw [linkCost,linkCost,inv_one,mul_one,mul_one,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Cross.linkFactor_nonneg α)
  rw [mul_add,mul_comm ((t⁻¹)^2),mul_comm ((t⁻¹)^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left hi (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity))

lemma pay {B C : ℝ} {d : ℕ} (h : C ≤ ((t⁻¹)^2)^d * B)
    (hc : 0 ≤ C) (ht : t ∈ Set.Ioc (0:ℝ) 1) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (m : ℕ) :
    C * ray m * MassBound.bill t⁻¹ Z l ≤
      ((t⁻¹)^2)^(k+d) * (B * Minor.total Z l * ray m) := by
  have h₁ := ScalarMass.price_le Z l ht
  have h₂ := mul_le_mul_of_nonneg_right h (Tail.ray_pos m).le
  exact (mul_le_mul h₂ h₁ (MassBound.bill_nonneg (inv_pos.mpr ht.1).le Z l)
    ((mul_nonneg hc (Tail.ray_pos m).le).trans h₂)).trans_eq (by rw [pow_add]; ring)

end ChargeLimit.Separated
