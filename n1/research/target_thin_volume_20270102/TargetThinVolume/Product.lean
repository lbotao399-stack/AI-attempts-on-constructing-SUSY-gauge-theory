import TargetThinVolume.Owners

/-! A block may extend across arbitrarily many cells. The exponent is paid once per cell regardless of the partition or any block signs. -/

namespace TargetThinVolume
noncomputable section
open Finset
open scoped BigOperators
variable {k : ℕ} {w M ρ : ℝ} {s t : Finset (Fin k)}
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C]
  {d : Finset (Fin k) → ℝ} {m : ℕ} {r : ℝ}
def blockWeight (d : Finset (Fin k) → ℝ) (ρ r M : ℝ)
    (g : C → Fin k → I) (f : C → Fin m → I) (i : I) : ℝ :=
  ∏ c, localWeight d ρ r M (g c) (f c) i

def base (k m : ℕ) (w ρ r M : ℝ) : ℝ :=
  ρ ^ k * M ^ degree k w * r ^ m

theorem product_bound (h : ready d w) (p : 0 ≤ ρ) (b : 0 ≤ r) (z : 1 ≤ M)
    (g : C → Fin k → I) (f : C → Fin m → I) :
    base k m w ρ r M ^ Fintype.card C ≤ ∏ i, blockWeight d ρ r M g f i := by
  have x : 0 < M := zero_lt_one.trans_le z
  have y : 0 ≤ base k m w ρ r M := by unfold base; positivity
  unfold blockWeight
  rw [prod_comm,← card_univ,← prod_const]
  refine prod_le_prod (fun _ _ => y) (fun c _ => ?_)
  unfold localWeight base
  rw [prod_mul_distrib,spectator]
  exact mul_le_mul_of_nonneg_right (split_price h p z _) (pow_nonneg b _)

theorem base_pos (k m : ℕ) (w : ℝ) (p : 0 < ρ) (b : 0 < r) (z : 1 ≤ M) :
    0 < base k m w ρ r M := by
  have x : 0 < M := zero_lt_one.trans_le z
  unfold base
  positivity

end
end TargetThinVolume

#print axioms TargetThinVolume.blockWeight
#print axioms TargetThinVolume.base
#print axioms TargetThinVolume.product_bound
#print axioms TargetThinVolume.base_pos
