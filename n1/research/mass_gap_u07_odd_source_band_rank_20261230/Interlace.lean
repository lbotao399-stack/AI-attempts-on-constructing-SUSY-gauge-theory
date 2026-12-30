import ParityRank.Pairs
import VacuumRank.Center

/-! Interlaced four-slot cost with the same budget and the vacuum mean. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver XuGap.ObserverRank
open scoped Matrix.L2OpNorm ComplexConjugate
variable {α ι : Type} [Fintype α] [Fintype ι]
  {A B : Matrix α ι ℂ} {Z Y X V : Matrix α α ℂ} {m : ℝ}

def woven (Z Y X V : Matrix α α ℂ) (i j : α) :=
  pfFour (Z i i) (X i j) (Y i j) (conj (Y j i)) (V i j) (conj (Z j j))

def joined (Z Y X V : Matrix α α ℂ) := ∑ i, ∑ j, woven Z Y X V i j

def partners (m : ℝ) (A : Matrix α ι ℂ) (X : Matrix α α ℂ) :=
  ∀ i j, ‖X i j‖^2 ≤ channel m A i * channel m A j

omit [Fintype α] in
theorem interlace (hm : 0 ≤ m) (ha : partners m A X) (hb : partners m B V)
    (i j : α) :
    2 * ‖woven Z Y X V i j - Z i i * conj (Z j j)‖ ≤
      paid m A B Z Y i j + paid m A B Z Y j i :=
  interlaced_bound _ _ _ _ _ _ (ha i j) (hb i j)
    (mul_nonneg (channel_pos hm _ _) (channel_pos hm _ _))
    (mul_nonneg (channel_pos hm _ _) (channel_pos hm _ _))

theorem identity_sum (Z : Matrix α α ℂ) :
    trace Z * conj (trace Z) = ∑ i, ∑ j, Z i i * conj (Z j j) := by
  simp only [trace,diag_apply,map_sum,sum_mul,mul_sum]
  rw [sum_comm]

theorem price_sum (hm : 0 ≤ m) (ha : partners m A X) (hb : partners m B V) :
    ‖trace Z * conj (trace Z) - joined Z Y X V‖ ≤ budget m A B Z Y := by
  rw [norm_sub_rev,identity_sum,joined,budget,← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  have he := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => interlace (Z:=Z) (Y:=Y) hm ha hb i j))
  simp only [← mul_sum,sum_add_distrib] at he
  rw [sum_comm (f:=fun i j => paid m A B Z Y j i)] at he
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
  linarith

theorem centered_pay (hm : 0 ≤ m) (ha : partners m A X) (hb : partners m B V) (μ : ℂ) :
    ‖trace Z - μ‖^2 ≤
      VacuumRank.center (joined Z Y X V) μ (trace Z) 1 + budget m A B Z Y :=
  (VacuumRank.center_price _ _ _).trans (add_le_add le_rfl (price_sum hm ha hb))

#print axioms ParityRank.woven
#print axioms ParityRank.joined
#print axioms ParityRank.partners
#print axioms ParityRank.interlace
#print axioms ParityRank.identity_sum
#print axioms ParityRank.price_sum
#print axioms ParityRank.centered_pay

end ParityRank
end
