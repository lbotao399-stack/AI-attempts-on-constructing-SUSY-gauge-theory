import InteriorJets.Held

/-! Sum all selected exterior terms at the same held input. Derivative multiplicity is linear in the number of guard positions before taking the requested power. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {ι χ J T Seed E : Type} [Fintype ι] [Fintype χ] (coord : J × χ ↪ ι)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K n : ℕ}
    (blocked : Seed → Finset T) (g : Fin n → Record T J)
    {R d : ℝ} (pr : 0 < R) (lo : 1 < d) (hi : d < 2)
    (Z : E → ι → ℝ) (x : E) (dz : ContDiff ℝ K Z)
variable
    {D H : ℝ} (hd : 0 ≤ D) (hh : 1 ≤ H)
    (cost : ∀ j k, k ≤ K →
      ‖iteratedFDeriv ℝ k (fun u => radial coord (2*R) (8*R) j (Z u)) x‖ ≤ (H*D)^k ∧
      ‖iteratedFDeriv ℝ k (fun u => radial coord R (d*R) j (Z u)) x‖ ≤ (H*D)^k)
    {Y : Type} [Fintype Y] (f : Y → E → ℂ) {C P : ℝ}
    (df : ∀ y, ContDiff ℝ K (f y))
    (price : ∀ k ≤ K, ∑ y, ‖iteratedFDeriv ℝ k (f y) x‖ ≤ C^k * P)

omit [Fintype ι] in
theorem count (B : ℝ) :
    (∑ i, reads (g i) (fun _ => B) (fun _ => B)) =
      4 * B * ∑ i, ((g i).guards.length:ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [reads,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

include dz pr lo hi hd hh cost df price in
theorem held_price (k : ℕ) (hk : k ≤ K) :
    (∑ p : picks g, ∑ y, ‖iteratedFDeriv ℝ k (split coord blocked g R d Z (f y) p) x‖) ≤
       (4*(H*D)*(∑ i, ((g i).guards.length:ℝ)) + C)^k * P := by
  have h : 0 ≤ H * D := mul_nonneg (zero_le_one.trans hh) hd
  have lt := (one_mul R).symm.trans_lt (mul_lt_mul_of_pos_right lo pr)
  have lt' := mul_lt_mul_of_pos_right hi pr
  rw [← count g]
  exact parts_price x blocked g
    (fun j u => radial coord (2*R) (8*R) j (Z u))
    (fun j u => radial coord R (d*R) j (Z u))
    (fun _ => H*D) (fun _ => H*D) (fun _ => h) (fun _ => h)
    (fun j => radial_range coord j _) (fun j => radial_range coord j _)
    (fun j => Guarded.inside coord j (Z x) pr lt lt')
    (radial_map coord Z dz (2*R) (8*R)) (radial_map coord Z dz R (d*R))
    (fun j i e => (cost j i e).1) (fun j i e => (cost j i e).2) f df price k hk

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.count
#print axioms XuGap.InteriorJets.held_price
