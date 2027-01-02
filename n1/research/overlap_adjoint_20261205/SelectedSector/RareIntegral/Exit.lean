import RareIntegral.Cost

/-! Only the earlier guards enter a selected exit. The rate is linear in the length, and the sum of the nonnegative zeroth-order exit values is at most one. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open InteriorJets (fixed fixed_smooth finite_orders)
open FrozenLog (square square_scale)
open Filter Topology MeasureTheory
open WickJets (priced)
open ProtectedIntegral (cutoff charge charge_nn)
open scoped ContDiff
variable {R D A B : ℝ} {v : Fin 3 → ℝ} {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {f : E → Fin 3 → ℝ} {F : E → ℂ}
open Guarded (share telescope)
variable {k : ℕ} {Z : E → Fin k → Fin 3 → ℝ}
    (hr : 0 < R) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (p : ∀ j, HeldChart.speed N u A D (fun w => Z w j))

def interior (R : ℝ) (z : Fin k → Fin 3 → ℝ) := ∏ j, inner R (z j)

def piece (R : ℝ) (z : Fin k → Fin 3 → ℝ) := share (fun j => rare R (z j))

theorem piece_nn (R : ℝ) (z : Fin k → Fin 3 → ℝ) (i : Fin k) :
    0 ≤ piece R z i := Guarded.share_nonneg _ (fun _ => rare_range _ _) i

theorem piece_sum (R : ℝ) (z : Fin k → Fin 3 → ℝ) : ∑ i, piece R z i ≤ 1 := by
  rw [piece,telescope]
  exact sub_le_self _ (Guarded.prod_unit _ (fun _ => rare_range _ _)).1

theorem stop (d : 0 ≤ D) (q : priced N u D 1 F) (val : ‖1-F u‖ ≤ 1) :
    priced N u (2*D) 1 (fun w => 1-F w) := by
  have h := (WickJets.priced.const N u d (1:ℂ)).sub q
  rw [norm_one] at h
  exact h.shrink val d (by linarith) (by linarith)

include hr ha hd p in
theorem interior_cost :
    priced N u (k*rate N R A D) 1 (fun w => (interior R (Z w):ℂ)) := by
  simpa only [interior,Fintype.card_fin,Finset.card_univ,Complex.ofReal_prod] using
    ProtectedIntegral.combine Finset.univ (fun j w => (inner R (Z w j):ℂ))
      (fun j _ => inner_cost hr ha hd (p j))

include hr ha hd p in
theorem exit_cost (i : Fin k) :
    priced N u ((2+(k:ℝ))*rate N R A D) 1 (fun w => (piece R (Z w) i:ℂ)) := by
  have r := rate_nn hr ha hd N
  have t : ‖1-(rare R (Z u i):ℂ)‖ ≤ 1 := by
    have q := rare_range R (Z u i)
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr q.2)]
    exact sub_le_self _ q.1
  let a := Finset.univ.filter (fun j => j < i)
  have ex := (stop r (rare_cost hr ha hd (p i)) t).mul
    (ProtectedIntegral.combine a (fun j w => (rare R (Z w j):ℂ))
      (fun j _ => rare_cost hr ha hd (p j)))
  rw [one_mul] at ex
  have le : (a.card:ℝ) ≤ k := Nat.cast_le.mpr (by simpa using Finset.card_le_univ a)
  simp only [piece,share,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_prod]
  exact ex.enlarge (by positivity)
    (by rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right le r))
    zero_le_one le_rfl

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.interior
#print axioms XuGap.RareIntegral.piece
#print axioms XuGap.RareIntegral.piece_nn
#print axioms XuGap.RareIntegral.piece_sum
#print axioms XuGap.RareIntegral.stop
#print axioms XuGap.RareIntegral.interior_cost
#print axioms XuGap.RareIntegral.exit_cost
