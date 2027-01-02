import TargetThinVolume.Two
import TargetThinVolume.Four

/-! Assign each marked slot to its unique block in a coefficient. Different cells can use the same block. Empty fibres require no price. -/

namespace TargetThinVolume
noncomputable section
open Finset
open scoped BigOperators
variable {k : ℕ} {w M ρ : ℝ} {s t : Finset (Fin k)}
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C]
  {d : Finset (Fin k) → ℝ} {m : ℕ} {r : ℝ}
def part (g : Fin k → I) (i : I) : Finset (Fin k) := univ.filter fun x => g x = i

def localWeight (d : Finset (Fin k) → ℝ) (ρ r M : ℝ)
    (g : Fin k → I) (f : Fin m → I) (i : I) : ℝ :=
  weight d ρ M (part g i) * r ^ (part f i).card

theorem split_price (h : ready d w) (p : 0 ≤ ρ) (z : 1 ≤ M) (g : Fin k → I) :
    ρ ^ k * M ^ degree k w ≤ ∏ i, weight d ρ M (part g i) := by
  obtain ⟨a,l,u⟩ := h
  have t : 0 < M := zero_lt_one.trans_le z
  have e : ρ ^ k * M ^ degree k w = ∏ i, ∏ j ∈ part g i, (ρ * M ^ a j) := by
    unfold part
    rw [prod_fiberwise,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      ← Real.rpow_sum_of_pos t,u]
  rw [e]
  exact prod_le_prod (fun i _ => prod_nonneg fun j _ => by positivity)
    (fun i _ => atomic l p z _)

theorem spectator (f : Fin m → I) (r : ℝ) : ∏ i, r ^ (part f i).card = r ^ m := by
  have e := prod_fiberwise univ f (fun _ => r)
  simpa only [part,prod_const,card_univ,Fintype.card_fin] using e

end
end TargetThinVolume

#print axioms TargetThinVolume.part
#print axioms TargetThinVolume.localWeight
#print axioms TargetThinVolume.split_price
#print axioms TargetThinVolume.spectator
