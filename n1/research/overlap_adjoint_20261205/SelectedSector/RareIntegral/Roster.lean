import RareIntegral.Variation

/-! Keep an ordered list with every held and free read, including predicates. Blocked or direct factors are raw. Remote exponentials have exactly one exclusive principal or companion choice. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Guarded (Record remote picks branches edges fiber fresh)
open ProtectedIntegral (Plan Coefficient Form amplitude sample shield assemble bill)
open MovingIntegral (Input)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {J T Seed : Type} {s : Finset J} {d N : ℕ} {R t : ℝ}
    (p : Plan s (Fin d)) (blocked : Seed → Finset T) (rows : Fin d → Record T J)
    (a : Coefficient p) (U : Input s) (v z : J → Fin 3 → ℝ)

def Complete :=
  ∀ i, (∀ j ∈ p.uses i, j ∈ (rows i).guards) ∧
    ∀ j ∈ p.free i, j.val ∈ (rows i).guards

def guard (r : Record T J) (z : J → Fin 3 → ℝ) (i : Fin r.guards.length) :=
  z (r.guards.get i)

def selected (R t : ℝ) (b : picks rows) :=
  ∏ i, branch (p.kind i) (remote blocked (rows i)) R (sample p a i U) (shield p t i v)
    (guard (rows i) z) (b i)

def weight (R : ℝ) (b : picks rows) :=
  ∏ i, allowance d (p.kind i) (remote blocked (rows i)) R (guard (rows i) z) (b i)

theorem rejoin (hr : 0 < R) (t : ℝ) :
    ∑ b, selected p blocked rows a U v z R t b = assemble p t a U v := by
  unfold selected assemble
  rw [← Fintype.prod_sum (fun i => branch (p.kind i) (remote blocked (rows i))
    R (sample p a i U) (shield p t i v) (guard (rows i) z))]
  exact Finset.prod_congr rfl fun i _ => total hr _ _

theorem weight_nn (R : ℝ) (b : picks rows) : 0 ≤ weight p blocked rows z R b :=
  Finset.prod_nonneg fun _ _ => allowance_nn _ _ _ _

theorem weight_total (hr : 0 < R) :
    ∑ b, weight p blocked rows z R b = (1+((d:ℝ)+1)⁻¹)^d := by
  unfold weight
  rw [← Fintype.prod_sum (fun i => allowance d (p.kind i) (remote blocked (rows i))
    R (guard (rows i) z))]
  simp only [allowance_sum _ _ _ hr,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem weight_le (hr : 0 < R) :
    ∑ b, weight p blocked rows z R b ≤ Real.exp 1 := by
  rw [weight_total p blocked rows z hr]
  refine (pow_le_pow_left₀ (by positivity) (show 1+((d:ℝ)+1)⁻¹ ≤ Real.exp (((d:ℝ)+1)⁻¹)
    by rw [add_comm]; exact Real.add_one_le_exp _) d).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by rw [← div_eq_mul_inv,div_le_one (by positivity)]; linarith)

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.Complete
#print axioms XuGap.RareIntegral.guard
#print axioms XuGap.RareIntegral.selected
#print axioms XuGap.RareIntegral.weight
#print axioms XuGap.RareIntegral.rejoin
#print axioms XuGap.RareIntegral.weight_nn
#print axioms XuGap.RareIntegral.weight_total
#print axioms XuGap.RareIntegral.weight_le
