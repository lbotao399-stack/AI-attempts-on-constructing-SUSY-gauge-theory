import JetCost

/-!
# All joint, single and unmarked increments in the interacting expansion
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}

def jetPower (t : JetWord n) : ℕ → JetWord n
  | 0 => jetOne n
  | k+1 => t.times (jetPower t k)

def jetSeries (t : JetWord n) : ℕ → JetWord n
  | 0 => jetOne n
  | k+1 => (jetSeries t k).plus ((jetPower t (k+1)).scale (Nat.factorial (k+1) : ℂ)⁻¹)

theorem jet_power (t : JetWord n) (k : ℕ) : (jetPower t k).cost ≤ t.cost^k := by
  induction k with
  | zero => rw [jetPower,jet_one_price,pow_zero]
  | succ k ih =>
    rw [jetPower,pow_succ']
    exact (jet_product _ _).trans (mul_le_mul_of_nonneg_left ih (jet_positive t))

theorem jet_partial (t : JetWord n) (k : ℕ) :
    (jetSeries t k).cost ≤ ∑ j ∈ range (k+1), t.cost ^ j / (j.factorial:ℝ) := by
  induction k with
  | zero => simp [jetSeries,jet_one_price]
  | succ k ih =>
    rw [jetSeries,jet_add,jet_scale,norm_inv,Complex.norm_natCast,sum_range_succ]
    apply add_le_add ih
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (jet_power t _) (by positivity)

theorem jet_exp (t : JetWord n) (k : ℕ) : (jetSeries t k).cost ≤ Real.exp t.cost :=
  (jet_partial t k).trans (Real.sum_le_exp_of_nonneg (jet_positive t) _)

variable {ι : Type} (t : ι → JetWord n)

def jetPack : List ι → (List ι → Bool) → JetWord n
  | [],ok => if ok [] then jetOne n else jetZero n
  | i::l,ok => (jetPack l ok).plus ((t i).times (jetPack l (fun s => ok (i::s))))

def jetHits (l : List ι) : ℝ := (l.map fun i => (t i).cost).sum

theorem jet_pack (l : List ι) (ok : List ι → Bool) :
    (jetPack t l ok).cost ≤ Real.exp (jetHits t l) := by
  induction l generalizing ok with
  | nil =>
    simp only [jetPack,jetHits,List.map_nil,List.sum_nil,Real.exp_zero]
    split
    · rw [jet_one_price]
    rw [jet_zero_price]
    exact zero_le_one
  | cons i l ih =>
    rw [jetPack,jet_add,show jetHits t (i::l) = (t i).cost+jetHits t l from rfl,Real.exp_add]
    refine (add_le_add (ih ok) ((jet_product _ _).trans (mul_le_mul_of_nonneg_left
      (ih fun s => ok (i::s)) (jet_positive _)))).trans ?_
    rw [add_comm,←add_one_mul]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le

theorem jet_gas (l : List ι) (ok : List ι → Bool) (R : JetWord n) (k : ℕ) :
    wordCost 1 ((jetSeries R k).times (jetPack t l ok)).both ≤
      Real.exp (R.cost + jetHits t l) := by
  rw [Real.exp_add]
  exact (jet_both _).trans ((jet_product _ _).trans (mul_le_mul (jet_exp _ _) (jet_pack t l ok)
    (jet_positive _) (Real.exp_pos _).le))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.jet_power
#print axioms XuGap.MagneticGrid.jet_partial
#print axioms XuGap.MagneticGrid.jet_exp
#print axioms XuGap.MagneticGrid.jet_pack
#print axioms XuGap.MagneticGrid.jet_gas
