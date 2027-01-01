import ChargeLimit.ForestLength

/-! Each coordinate exchange costs one or two distinct plaquettes in the same fine cell. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

variable {G : Type} [Group G]
variable {U V : Links (N*2) G} {t s : Paper.Lattice (N*2) → G}

variable {L : G → ℝ}

def cell (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (i j : Fin 4) :=
  ∑ b : Bit, L (loop U (node x b) i j) ^ 2

def price (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (i j : Fin 4) :=
  Real.sqrt (2 * cell L U x i j)

def travel (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (i : Fin 4) (b : Bit) :=
  ∑ j ∈ active b, price L U x i j

lemma cell_nonneg (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (i j : Fin 4) :
    0 ≤ cell L U x i j := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma price_sq (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (i j : Fin 4) :
    price L U x i j ^ 2 = 2 * cell L U x i j :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (cell_nonneg _ _ _ _ _))

lemma one_price (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (b : Bit) (i j : Fin 4) :
    L (loop U (node x b) i j) ≤ price L U x i j := by
  have he : L (loop U (node x b) i j) ^ 2 ≤ cell L U x i j :=
    Finset.single_le_sum (f:=fun d => L (loop U (node x d) i j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  exact Real.le_sqrt_of_sq_le (by linarith [cell_nonneg L U x i j])

lemma two_price (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (i j : Fin 4)
    (h : b i = false) :
    L (loop U (node x b + unitStep i) i j) + L (loop U (node x b) i j) ≤ price L U x i j := by
  have hn : hi b i ≠ b := by
    intro he
    have := congrFun he i
    simp [h] at this
  have he := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun d => L (loop U (node x d) i j)^2)
    (Finset.subset_univ {hi b i,b}) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair hn] at he
  rw [Whitney.step_lo x h,price,cell]
  exact Real.le_sqrt_of_sq_le (by
    nlinarith [sq_nonneg (L (loop U (node x (hi b i)) i j) - L (loop U (node x b) i j))])

lemma travel_nonneg (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (i : Fin 4) (b : Bit) :
    0 ≤ travel L U x i b := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma extend (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (i : Fin 4) (h : b j = true) :
    travel L U x i (lo b j) + price L U x i j = travel L U x i b := by
  rw [travel,travel,active_lo,Finset.sum_erase_add _ _ (mem_active.mpr h)]

end ChargeLimit.Forest
