import ChargeLimit.ForestInduction
import ChargeLimit.ForestCount

/-! Uniform nonlinear coercivity in relative tree gauge. Each ordered plane is counted only once. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

variable {G : Type} [Group G]
variable {U V : Links (N*2) G} {t s : Paper.Lattice (N*2) → G}

variable {L : G → ℝ}

def distanceSq (L : G → ℝ) (U : Links (N*2) G) :=
  ∑ i, ∑ x : Lattice N, ∑ b, residual L U x b i ^ 2

def curvatureSq (L : G → ℝ) (U : Links N G) :=
  ∑ i, ∑ j, ∑ y : Lattice N, L (loop U y i j) ^ 2

lemma partial_sum (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (i : Fin 4) (b : Bit) :
    ∑ j ∈ active (lo b i), 2 * cell L U x i j ≤
      ∑ j, hit b j * (2 * cell L U x i j) := by
  rw [active_lo]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i (active b))
    (fun j _ _ => mul_nonneg (by norm_num) (cell_nonneg L U x i j))).trans_eq ?_
  simp [active,hit,Finset.sum_filter]

lemma Length.cell_bound (h : Length L) (hf : Fixed U) (x : Lattice N) (i : Fin 4) :
    ∑ b, residual L U x b i ^ 2 ≤ 32 * ∑ j, cell L U x i j := by
  have hb (b : Bit) : residual L U x b i ^ 2 ≤
      ∑ j, (((active (lo b i)).card:ℝ) * hit b j) * (2 * cell L U x i j) := by
    have he := (h.active_bound hf x i b).trans
      (mul_le_mul_of_nonneg_left (partial_sum L U x i b) (Nat.cast_nonneg _))
    simpa only [Finset.mul_sum,mul_assoc] using he
  refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (sixteen i j)
    (mul_nonneg (by norm_num) (cell_nonneg L U x i j))).trans_eq (by ring)

theorem Length.global_bound (h : Length L) (hf : Fixed U) :
    distanceSq L U ≤ 32 * curvatureSq L U := by
  rw [distanceSq,curvatureSq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Whitney.sum (N:=N)]
  conv_rhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => h.cell_bound hf x i

theorem Length.reduced (h : Length L) (U : Links (N*2) G) :
    distanceSq L (reduce U) ≤ 32 * curvatureSq L U := by
  simpa only [curvatureSq,reduce,h.invariant] using h.global_bound (fixed U)

end ChargeLimit.Forest
