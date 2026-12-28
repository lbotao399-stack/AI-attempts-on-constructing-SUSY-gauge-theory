import TwoPlanes

/-!
# Quantitative product estimate on the two magnetic orbits
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {L M : ℕ} [NeZero L] [NeZero M]
  (p : Orbit ι L) (q : Orbit κ M)

theorem chain_scalar {s x a b c : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x)
    (e : Real.sqrt s * x ≤ a + 1/2*b + 33*c) :
    s*x^2 ≤ 2*a^2 + 5000*(b^2+c^2) := by
  have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hx) e 2
  rw [mul_pow,Real.sq_sqrt hs] at h
  linarith only [h,sq_nonneg (a-(1/2*b+33*c)),sq_nonneg (1/2*b-33*c),
    sq_nonneg b,sq_nonneg c]

def xForm (p : Orbit ι L) (b : Bool) (v : Line ι) : Line ι :=
  if b then rising p v else falling p v

def away (p : Orbit ι L) (b : Bool) (v : Line ι) : Line ι :=
  if b then v else v - keep p v

def xCost (p : Orbit ι L) (b : Bool) (v : Line ι) : ℝ :=
  2*‖xForm p b v‖^2 + 5000*(‖secondX p v‖^2+‖secondY p v‖^2)

theorem line_bound (h : speed L ≤ 1/16) (e : Even L) (b : Bool) (v : Line ι) :
    speed L * ‖away p b v‖^2 ≤ xCost p b v := by
  apply chain_scalar (speed_positive L).le (norm_nonneg _)
  cases b
  · exact falling_bound p h v
  · exact rising_bound p h e v

def costBoth (b c : Bool) (u : Line (ι × κ)) : ℝ :=
  (∑ j, xCost p b (col u j)) + (∑ i, xCost q c (row u i))

theorem norm_cols (u : Line (ι × κ)) : ‖u‖^2 = ∑ j, ‖col u j‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,sum_comm]
  simp only [PiLp.norm_sq_eq_of_L2,col,put_eval]

theorem norm_rows (u : Line (ι × κ)) : ‖u‖^2 = ∑ i, ‖row u i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  simp only [PiLp.norm_sq_eq_of_L2,row,put_eval]

omit [NeZero L] [NeZero M] in
theorem both_away (b c : Bool) (u : Line (ι × κ))
    (test : b=false → c=false → twoPlanes (chainSpace p) (chainSpace q) u=0) :
    ‖u‖^2 ≤ (∑ j, ‖away p b (col u j)‖^2) + (∑ i, ‖away q c (row u i)‖^2) := by
  cases b
  · cases c
    · have t := failed_read (chainSpace p) (chainSpace q) u (test rfl rfl)
      rw [norm_cols (u-_),norm_rows (u-holdSecond _ _)] at t
      exact t
    · rw [norm_rows u]
      exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => sq_nonneg _))
  · rw [norm_cols u]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))

theorem planes_bound (hp : speed L ≤ 1/16) (hq : speed M ≤ 1/16)
    (ep : Even L) (eq : Even M) {s : ℝ} (hs : 0 ≤ s)
    (sp : s ≤ speed L) (sq : s ≤ speed M)
    (b c : Bool) (u : Line (ι × κ))
    (test : b=false → c=false → twoPlanes (chainSpace p) (chainSpace q) u=0) :
    s*‖u‖^2 ≤ costBoth p q b c u := by
  refine (mul_le_mul_of_nonneg_left (both_away p q b c u test) hs).trans ?_
  rw [mul_add,mul_sum,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro j _
    exact (mul_le_mul_of_nonneg_right sp (sq_nonneg _)).trans (line_bound p hp ep _ _)
  · apply sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_right sq (sq_nonneg _)).trans (line_bound q hq eq _ _)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.chain_scalar
#print axioms XuGap.MagneticGrid.line_bound
#print axioms XuGap.MagneticGrid.norm_cols
#print axioms XuGap.MagneticGrid.norm_rows
#print axioms XuGap.MagneticGrid.both_away
#print axioms XuGap.MagneticGrid.planes_bound
