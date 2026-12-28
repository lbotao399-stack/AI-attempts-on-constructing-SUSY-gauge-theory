import SphereChord

/-!
# A covering with eight choices of signed coordinate

Group the other three real coordinates by intervals of length
1/q. No lower bound on a chart Jacobian is assumed.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental)

theorem pivot_inequality (a b : ℝ) (x y : Fin 3 → ℝ)
    (u : a^2 + ∑ i, x i^2 = 1) (v : b^2 + ∑ i, y i^2 = 1)
    (p : 1 ≤ (a+b)^2) :
    (a-b)^2 + ∑ i, (x i-y i)^2 ≤ 5 * ∑ i, (x i-y i)^2 := by
  have e : ∑ i, (x i+y i)*(x i-y i) = (b-a)*(b+a) := by
    simp_rw [show ∀ i, (x i+y i)*(x i-y i) = x i^2-y i^2 from fun i => by ring,
      Finset.sum_sub_distrib]
    linarith
  have g : ∑ i, (x i+y i)^2 ≤ 4 := by
    have r : ∑ i, (x i+y i)^2 ≤ ∑ i, 2*(x i^2+y i^2) :=
      sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i-y i)]
    rw [← Finset.mul_sum,Finset.sum_add_distrib] at r
    linarith only [r,u,v,sq_nonneg a,sq_nonneg b]
  have t := sum_mul_sq_le_sq_mul_sq univ (fun i => x i+y i) (fun i => x i-y i)
  rw [e] at t
  have h := t.trans (mul_le_mul_of_nonneg_right g (sum_nonneg fun _ _ => sq_nonneg _))
  have m := mul_le_mul_of_nonneg_left p (sq_nonneg (a-b))
  linarith only [h,m]

def bin (q : ℕ) (u : SU2) (i : Fin 4) : Fin (2*q+1) :=
  ⟨⌊(rowFour u i+1)*q⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    nlinarith [(abs_le.mp (row_bound u i)).2,Nat.cast_nonneg (α := ℝ) q]))⟩

theorem bin_width {q : ℕ} (hq : 0 < q) {u v : SU2} {i : Fin 4} (h : bin q u i = bin q v i) :
    (rowFour u i - rowFour v i)^2 ≤ (q:ℝ)⁻¹^2 := by
  have eq : ⌊(rowFour u i+1)*q⌋₊ = ⌊(rowFour v i+1)*q⌋₊ := congrArg Fin.val h
  have e (w : SU2) : 0 ≤ (rowFour w i + 1) * q := mul_nonneg
    (by linarith [(abs_le.mp (row_bound w i)).1]) (by positivity)
  have a := Nat.floor_le (e u)
  have b := Nat.lt_floor_add_one ((rowFour u i + 1)*q)
  rw [eq] at a b
  have t : |rowFour u i-rowFour v i| ≤ (q:ℝ)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity),←abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q),
        ←abs_mul,abs_le]
    constructor <;> linarith only [a,b,Nat.floor_le (e v),Nat.lt_floor_add_one ((rowFour v i+1)*q)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) t 2

abbrev Cells (q : ℕ) := Fin 4 × Bool × (Fin 3 → Fin (2*q+1))

def cell (q : ℕ) (u : SU2) : Cells q :=
  let j := (row_pivot u).choose
  (j,decide (0 ≤ rowFour u j),fun i => bin q u (j.succAbove i))

theorem pivot_sign {a b : ℝ} (ha : 1/2 ≤ |a|) (hb : 1/2 ≤ |b|)
    (e : decide (0 ≤ a) = decide (0 ≤ b)) : 1 ≤ (a+b)^2 := by
  have eq : 0 ≤ a ↔ 0 ≤ b := by simpa using e
  by_cases t : 0 ≤ a
  · rw [abs_of_nonneg t] at ha
    rw [abs_of_nonneg (eq.mp t)] at hb
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge t)] at ha
    rw [abs_of_neg (lt_of_not_ge (mt eq.mpr t))] at hb
    nlinarith

theorem cell_bound {q : ℕ} (hq : 0 < q) {u v : SU2} (h : cell q u = cell q v) :
    ‖fundamental u - fundamental v‖^2 ≤ 15 * (q:ℝ)⁻¹^2 := by
  let i := (row_pivot u).choose
  have e : i = (row_pivot v).choose := congrArg Prod.fst h
  have hu := (row_pivot u).choose_spec
  have hv := (row_pivot v).choose_spec
  have a : decide (0 ≤ rowFour u i) = decide (0 ≤ rowFour v (row_pivot v).choose) :=
    congrArg (fun z => z.2.1) h
  rw [←e] at hv a
  have t := pivot_sign hu hv a
  have f (w : SU2) := row_unit w
  simp_rw [Fin.sum_univ_succAbove (fun j : Fin 4 => _ ) i] at f
  rw [row_distance,Fin.sum_univ_succAbove _ i]
  refine (pivot_inequality _ _ (fun j => rowFour u (i.succAbove j))
    (fun j => rowFour v (i.succAbove j)) (f u) (f v) t).trans ?_
  have b (j : Fin 3) : bin q u (i.succAbove j) =
      bin q v ((row_pivot v).choose.succAbove j) := congrArg (fun z => z.2.2 j) h
  rw [←e] at b
  rw [Fin.sum_univ_three]
  linarith only [bin_width hq (b 0),bin_width hq (b 1),bin_width hq (b 2)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pivot_inequality
#print axioms XuGap.MagneticGrid.bin_width
#print axioms XuGap.MagneticGrid.pivot_sign
#print axioms XuGap.MagneticGrid.cell_bound
