import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The identity-link on-site kernel of 1-D in FE (16).
The vector part cancels on the four-axis antiperiodic grid. -/
noncomputable section
open Real
namespace XuGap.Sprint30.Free

abbrev Mode (n : ℕ) := Fin 4 → Fin n

variable {n : ℕ}

def angle (k : Fin n) : ℝ := ((2 * k.val + 1 : ℝ) * π) / n

def reflect (n : ℕ) : Equiv.Perm (Mode n) where
  toFun p i := (p i).rev
  invFun p i := (p i).rev
  left_inv _ := funext fun _ => Fin.rev_rev _
  right_inv _ := funext fun _ => Fin.rev_rev _

theorem reverse_angle (k : Fin n) : angle k.rev = 2 * π - angle k := by
  have h : k.rev.val + k.val + 1 = n := by
    change n - (k.val + 1) + k.val + 1 = n
    omega
  have h' : (k.rev.val : ℝ) + k.val + 1 = n := by exact_mod_cast h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold angle
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hn]
  linarith only [congrArg (fun x : ℝ => 2 * π * x) h']

def w (p : Mode n) : ℝ := -1 + ∑ i, (1 - cos (angle (p i)))

def ss (p : Mode n) : ℝ := ∑ i, sin (angle (p i)) ^ 2

def radius (p : Mode n) : ℝ := Real.sqrt (w p ^ 2 + ss p)

def scalar (p : Mode n) : ℝ := (1 - w p / radius p) / 2

def vector (i : Fin 4) (p : Mode n) : ℝ := sin (angle (p i)) / radius p

def diagonal (n : ℕ) : ℝ :=
  (∑ p : Mode n, scalar p) / (Fintype.card (Mode n) : ℝ)

theorem reverse_radius (p : Mode n) : radius (reflect n p) = radius p := by
  simp only [radius, w, ss, reflect, Equiv.coe_fn_mk, reverse_angle,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, neg_sq]

theorem vector_sum_zero (n : ℕ) (i : Fin 4) :
    ∑ p : Mode n, vector i p = 0 := by
  have hv : ∀ p : Mode n, vector i (reflect n p) = -vector i p := by
    intro p
    unfold vector
    rw [reverse_radius]
    change sin (angle (p i).rev) / _ = _
    rw [reverse_angle, Real.sin_two_pi_sub, neg_div]
  have h := Equiv.sum_comp (reflect n) (vector i)
  simp_rw [hv, Finset.sum_neg_distrib] at h
  linarith

theorem radius_sq (p : Mode n) : radius p ^ 2 = w p ^ 2 + ss p := by
  have h : 0 ≤ ss p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) h)

theorem scalar_nonneg (p : Mode n) : 0 ≤ scalar p := by
  have h : 0 ≤ ss p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0 : 0 ≤ radius p := Real.sqrt_nonneg _
  unfold scalar
  rcases h0.eq_or_lt with hr | hr
  · rw [← hr, div_zero]
    norm_num
  have h1 : w p ≤ radius p := by nlinarith only [h, h0, radius_sq p]
  have h2 : w p / radius p ≤ 1 := (div_le_one hr).2 h1
  linarith

theorem diagonal_pos (hn : 1 < n) : 0 < diagonal n := by
  let k : Fin n := ⟨0, by omega⟩
  let p : Mode n := fun _ => k
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have ha : angle k = π / n := by simp [k, angle]
  have hθ : 0 < sin (angle k) := by
    rw [ha]
    exact Real.sin_pos_of_pos_of_lt_pi
      (div_pos Real.pi_pos (by linarith)) (div_lt_self Real.pi_pos hn')
  have hs : 0 < ss p := Finset.sum_pos
    (fun _ _ => pow_pos hθ 2) Finset.univ_nonempty
  have hr : 0 < radius p := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) hs)
  have hw : w p < radius p := by nlinarith only [hs, hr, radius_sq p]
  have hp : 0 < scalar p :=
    div_pos (sub_pos.mpr ((div_lt_one hr).2 hw)) (by norm_num)
  haveI : Nonempty (Mode n) := ⟨p⟩
  exact div_pos (Finset.sum_pos' (fun j _ => scalar_nonneg j)
    ⟨p, Finset.mem_univ _, hp⟩) (by exact_mod_cast Fintype.card_pos)

end XuGap.Sprint30.Free

#print axioms XuGap.Sprint30.Free.reverse_angle
#print axioms XuGap.Sprint30.Free.reverse_radius
#print axioms XuGap.Sprint30.Free.vector_sum_zero
#print axioms XuGap.Sprint30.Free.radius_sq
#print axioms XuGap.Sprint30.Free.scalar_nonneg
#print axioms XuGap.Sprint30.Free.diagonal_pos
