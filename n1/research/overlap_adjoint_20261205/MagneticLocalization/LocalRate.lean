import LocalFour
import LocalTrace

/-!
# The exact second-root contraction on every pair of four-box placements
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

variable [NeZero n] [NeZero m]

def twoRoot (q r : Placement m) (c : Site (n*m) → Site (n*m) → ℝ)
    (i j : Site n) :=
  (weight m)^2 * ∑ x, ∑ y, c (placed n m q (i,x)) (placed n m r (j,y))

theorem twoRoot_sum (q r : Placement m) (c : Site (n*m) → Site (n*m) → ℝ)
    (i : Site n) :
    ∑ j, twoRoot q r c i j =
      (weight m)^2 * ∑ x, ∑ y, c (placed n m q (i,x)) y := by
  unfold twoRoot
  rw [←mul_sum,sum_comm]
  refine congrArg (fun a : ℝ => weight m ^ 2 * a) (sum_congr rfl (fun x _ => ?_))
  rw [←Fintype.sum_prod_type' (fun j y => c (placed n m q (i,x)) (placed n m r (j,y)))]
  exact (placed n m r).sum_comp (c (placed n m q (i,x)))

theorem twoRoot_bound (q r : Placement m) {c : Site (n*m) → Site (n*m) → ℝ}
    {C : ℝ} (a : ∀ x, ∑ y, c x y ≤ C) (i : Site n) :
    ∑ j, twoRoot q r c i j ≤ (m:ℝ)⁻¹*C := by
  rw [twoRoot_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun x _ =>
    a (placed n m q (i,x))) (sq_nonneg (weight m))).trans_eq ?_
  have f : Fintype.card (Site m) = m^4 := by simp [Site]; ring
  rw [sum_const,card_univ,f,nsmul_eq_mul,Nat.cast_pow,←mul_assoc,mul_comm _ ((m:ℝ)^4),weight_sq]

omit [NeZero n] [NeZero m] in
theorem averaged_rows {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    (A : α → β → ℝ) {t : ℝ} (p : ∀ i, ∑ j, A i j ≤ t) :
    ∑ j, ((Fintype.card α:ℝ)⁻¹ * ∑ i, A i j) ≤ t := by
  have q : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [←mul_sum,sum_comm,inv_mul_le_iff₀ q]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using (sum_le_sum (s:=univ) fun i _ => p i)

theorem twoRoot_average {c : Site (n*m) → Site (n*m) → ℝ} {C : ℝ}
    (a : ∀ x, ∑ y, c x y ≤ C) (i : Site n) :
    ∑ j, ((Fintype.card (Placement m × Placement m):ℝ)⁻¹ *
      ∑ s : Placement m × Placement m, twoRoot s.1 s.2 c i j) ≤ (m:ℝ)⁻¹*C :=
  averaged_rows (α:=Placement m × Placement m) (β:=Site n) (t:=(m:ℝ)⁻¹*C)
    (fun s j => twoRoot (n:=n) (m:=m) s.1 s.2 c i j)
    (fun s => twoRoot_bound (n:=n) (m:=m) s.1 s.2 a i)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.twoRoot_sum
#print axioms XuGap.MagneticGrid.Centered.twoRoot_bound
#print axioms XuGap.MagneticGrid.Centered.averaged_rows
#print axioms XuGap.MagneticGrid.Centered.twoRoot_average

/-!
# Depth-independent cost of a joined term before the switch
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

open Filter Topology

def highCost (r C : ℝ) := C^3 / (1-r^30)
def lowCost (r C : ℝ) := 4 * highCost r C + C^3 / r^30 * (1-r^18)⁻¹
def finalCost (r C : ℝ) := C * (lowCost r C + C^2)

variable {r C : ℝ} {u N : ℕ}

theorem highCost_pos (p : 0 < r) (q : r < 1) (h : 0 ≤ C) : 0 ≤ highCost r C :=
  div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ p.le q.le))

theorem highCost_step (p : 0 < r) (q : r < 1) (C : ℝ) :
    r^30 * highCost r C + C^3 = highCost r C := by
  have h : 0 < 1-r^30 := sub_pos.mpr (pow_lt_one₀ p.le q (by decide))
  have b := mul_div_cancel₀ (C^3) h.ne'
  unfold highCost
  linarith only [b]

theorem joint_high (p : 0 < r) (q : r < 1) (h : 0 ≤ C) (Z : ℕ → ℝ)
    (endCost : Z N = 0)
    (step : ∀ k, u ≤ k → k < N → Z k ≤ r^30 * Z (k+1) + C^3)
    (l : ℕ) (hu : u ≤ l) (hn : l ≤ N) : Z l ≤ highCost r C := by
  induction hn using Nat.decreasingInduction with
  | self => rw [endCost]; exact highCost_pos p q h
  | of_succ k e ih =>
    refine (step k hu e).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)) le_rfl).trans_eq
      (highCost_step p q C)

theorem tail_sum (p : 0 < r) (q : r < 1) (d : ℕ) :
    ∑ s ∈ range d, (r^18)^s ≤ (1-r^18)⁻¹ := by
  have a : 0 ≤ r^18 := by positivity
  have b : r^18 < 1 := pow_lt_one₀ p.le q (by decide)
  exact ((summable_geometric_of_lt_one a b).sum_le_tsum (range d) (fun _ _ => by positivity)
    ).trans_eq (tsum_geometric_of_lt_one a b)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.highCost_pos
#print axioms XuGap.MagneticGrid.Centered.highCost_step
#print axioms XuGap.MagneticGrid.Centered.joint_high
#print axioms XuGap.MagneticGrid.Centered.tail_sum

/-!
# Two signed differences and the endpoint exponent without a depth loss
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

open Filter Topology
variable {r C : ℝ} {u N : ℕ}

theorem joint_low_step (p : 0 < r) (C t : ℝ) (d : ℕ) :
    r^30 * ((r^30)^d * (4 * highCost r C + C^3 / r^30 * t)) + C^3 * (r^48)^d =
    (r^30)^(d+1) * (4 * highCost r C + C^3 / r^30 * (t + (r^18)^d)) := by
  have e : (r^48)^d = (r^30)^d * (r^18)^d := by
    rw [←mul_pow,←pow_add]
  rw [pow_succ,e]
  have a := div_mul_cancel₀ (C^3) (pow_ne_zero 30 p.ne')
  linear_combination -((r^30)^d * (r^18)^d) * a

theorem joint_low (p : 0 < r) (q : r < 1) (h : 0 ≤ C) (Z : ℕ → ℝ)
    (endCost : Z u ≤ 4*highCost r C)
    (step : ∀ k, k < u → Z k ≤ r^30 * Z (k+1) + C^3 * (r^48)^(u-(k+1))) :
    Z 0 ≤ (r^30)^u * lowCost r C := by
  have w (k : ℕ) (e : k ≤ u) : Z k ≤ (r^30)^(u-k) *
      (4*highCost r C + C^3 / r^30 * ∑ s ∈ range (u-k), (r^18)^s) := by
    induction e using Nat.decreasingInduction with
    | self => simpa using endCost
    | of_succ k e ih =>
      have a : u-k = u-(k+1)+1 := by omega
      refine (step k e).trans ?_
      refine (add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl).trans_eq ?_
      rw [a,sum_range_succ]
      exact joint_low_step p C _ _
  have b := w 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at b
  exact b.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (tail_sum p q u) (by positivity))) (by positivity))

theorem final_small (p : 0 < r) (q : r < 1) (C : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∃ u : ℕ, finalCost r C * (r^30)^u ≤ ε := by
  have a : 0 ≤ r^30 := by positivity
  have b : r^30 < 1 := pow_lt_one₀ p.le q (by decide)
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul (finalCost r C)
  rw [mul_zero] at e
  obtain ⟨u,k⟩ := (e.eventually (gt_mem_nhds h)).exists
  exact ⟨u,le_of_lt k⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.joint_low_step
#print axioms XuGap.MagneticGrid.Centered.joint_low
#print axioms XuGap.MagneticGrid.Centered.final_small

/-!
# Two assignments and the joined coefficient on a common step
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

variable {X Y D E : Type} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup D] [SeminormedAddCommGroup E]

structure jointAction (X Y D E : Type) [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup D] [SeminormedAddCommGroup E] where
  together : D →+ E
  separate : X →+ Y →+ E

def jointAction.read (a : jointAction X Y D E) (d : D) (x : X) (y : Y) :=
  a.together d + a.separate x y

def exchangeSum (f : Bool → Bool → D) :=
  f false false - f true false - (f false true - f true true)

theorem exchangeSum_bound (f : Bool → Bool → D) {r t : ℝ} (p : 0 ≤ r)
    (a : ∀ i j, r * ‖f i j‖ ≤ t) : r * ‖exchangeSum f‖ ≤ 4*t := by
  have h (x y z w : D) : ‖x-y-(z-w)‖ ≤ ‖x‖ + ‖y‖ + (‖z‖ + ‖w‖) :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  refine (mul_le_mul_of_nonneg_left (h _ _ _ _) p).trans ?_
  rw [mul_add,mul_add,mul_add]
  linarith only [a false false,a true false,a false true,a true true]

theorem jointAction.exchange (a : jointAction X Y D E) (d : Bool → Bool → D)
    (x : Bool → X) (y : Bool → Y) :
    exchangeSum (fun i j => a.read (d i j) (x i) (y j)) =
      a.read (exchangeSum d) (x false-x true) (y false-y true) := by
  simp only [exchangeSum,jointAction.read,map_sub,AddMonoidHom.sub_apply]
  abel

theorem jointAction.step (a : jointAction X Y D E) {r C : ℝ} {k : ℕ} (p : 0 < r)
    (h : 0 ≤ C) (g : ∀ z, ‖a.together z‖ ≤ r^31 * ‖z‖)
    (w : ∀ x y, r^k * ‖a.separate x y‖ ≤ C * ‖x‖ * ‖y‖)
    (z : D) (x : X) (y : Y) {t : ℝ}
    (u : ‖x‖ ≤ C*t) (v : ‖y‖ ≤ C*t) :
    r^k * ‖a.read z x y‖ ≤ r^30 * (r^(k+1) * ‖z‖) + C^3*t^2 := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg p.le k)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ((w x y).trans ?_)
  · refine (mul_le_mul_of_nonneg_left (g z) (by positivity)).trans_eq ?_
    ring
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left u h) v (norm_nonneg _)
      (mul_nonneg h ((norm_nonneg x).trans u))).trans_eq ?_
    ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.exchangeSum_bound
#print axioms XuGap.MagneticGrid.Centered.jointAction.exchange
#print axioms XuGap.MagneticGrid.Centered.jointAction.step

/-!
# The blocking ratio and the exact terminal exponent
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

variable {σ : HistoryScale}

def decayRate (σ : HistoryScale) := Real.exp (-Real.log σ.L/32)

theorem rate_pos (σ : HistoryScale) : 0 < decayRate σ := Real.exp_pos _

theorem rate_lt (σ : HistoryScale) : decayRate σ < 1 := by
  have p : 1 < (σ.L:ℝ) := by exact_mod_cast (lt_trans (by decide : 1 < 3) σ.hL)
  rw [decayRate,Real.exp_lt_one_iff]
  linarith only [Real.log_pos p]

theorem rate_grid (σ : HistoryScale) : decayRate σ ^ 32 = (σ.L:ℝ)⁻¹ := by
  have p : 0 < (σ.L:ℝ) := by exact_mod_cast σ.positive
  rw [decayRate,←Real.exp_nat_mul,show (↑(32:ℕ):ℝ)*(-Real.log σ.L/32) = -Real.log σ.L by
    norm_num; ring,Real.exp_neg,Real.exp_log p]

theorem rate_power (σ : HistoryScale) (u : ℕ) :
    ((decayRate σ ^ 30)^u)^16 = ((σ.L:ℝ)⁻¹)^(15*u) := by
  rw [←rate_grid,←pow_mul,←pow_mul,←pow_mul]
  congr 1
  ring

theorem twoRoot_slack [NeZero n] [NeZero m] (hm : σ.L = m)
    {c : Site (n*m) → Site (n*m) → ℝ} {C : ℝ}
    (a : ∀ x, ∑ y, c x y ≤ C) (i : Site n) :
    (decayRate σ)⁻¹ * (∑ j, ((Fintype.card (Placement m × Placement m):ℝ)⁻¹ *
      ∑ s : Placement m × Placement m, twoRoot s.1 s.2 c i j)) ≤ (decayRate σ)^31 * C := by
  have p := rate_pos σ
  refine (mul_le_mul_of_nonneg_left (twoRoot_average a i) (inv_nonneg.mpr p.le)).trans_eq ?_
  rw [←hm,←rate_grid,←mul_assoc,show decayRate σ ^ 32 =
    decayRate σ * decayRate σ ^ 31 from pow_succ' _ _,inv_mul_cancel_left₀ p.ne']

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rate_pos
#print axioms XuGap.MagneticGrid.Centered.rate_lt
#print axioms XuGap.MagneticGrid.Centered.rate_grid
#print axioms XuGap.MagneticGrid.Centered.rate_power
#print axioms XuGap.MagneticGrid.Centered.twoRoot_slack
