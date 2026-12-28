import Profiles
import XuGap.ActualFiniteSU2OverlapU01

/-!
# Quarter turns on the exact regulator grid

Use the first coordinate shift of the actual site type. Spin and
magnetic frames enter through the isometry on each bond.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01
open Real
variable {n : ℕ} [NeZero n]

def first : Equiv.Perm (Site n) where
  toFun x := advance x 0
  invFun x := (x.1-1,x.2)
  left_inv := by intro x; simp [advance]
  right_inv := by intro x; simp [advance]

theorem first_power (x : Site n) (k : ℕ) :
    ((first : Site n → Site n)^[k] x).1 = x.1 + (k : Fin n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ←add_assoc, ←ih]
    rfl

def gridAngle (J : ℕ) (x : Site n) : ℝ :=
  (x.1.val:ℝ) * J * (2*π) / n

theorem first_phase {k J : ℕ} (side : n = 4*k*J) (x : Site n) (t : ℝ) :
    profile (gridAngle J ((first : Site n → Site n)^[k] x) + t) =
    profile (gridAngle J x + (π/2 + t)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hs : (n:ℝ) = 4*k*J := by exact_mod_cast side
  have rat : (k:ℝ) * J * (2*π) / n = π/2 := by
    rw [div_eq_iff hn.ne']
    rw [hs]
    ring
  have val : ((first : Site n → Site n)^[k] x).1.val = (x.1.val + k)%n := by
    rw [first_power, Fin.val_add, Fin.val_natCast]
    simp
  let q := (x.1.val+k)/n
  have decomp : (((x.1.val+k)%n:ℕ):ℝ) + n * (q:ℝ) = (x.1.val:ℝ) + k := by
    exact_mod_cast Nat.mod_add_div (x.1.val+k) n
  have shift : gridAngle J ((first : Site n → Site n)^[k] x) + t +
      (↑(q*J):ℝ) * (2*π) = gridAngle J x + (π/2 + t) := by
    unfold gridAngle
    rw [val, ←rat, Nat.cast_mul, show (((x.1.val+k)%n:ℕ):ℝ) =
      (x.1.val:ℝ) + k - n*q from eq_sub_of_add_eq decomp]
    field_simp
    ring
  unfold profile
  rw [←shift, cos_add_nat_mul_two_pi]

theorem grid_capture {E : Type*} [NormedAddCommGroup E] (u : Site n → E)
    (T : Site n → E → E) (iso : ∀ i x, ‖T i x‖ = ‖x‖) {C : ℝ} (hC : 0 < C)
    (grad : (n:ℝ)^2 * (∑ i, ‖T i (u (advance i 0)) - u i‖^2) ≤ C^2 * ∑ i, ‖u i‖^2)
    {k J : ℕ} (side : n = 4*k*J) (scale : 6*C ≤ J) (r : ℝ) :
    (∑ i, ‖u i‖^2) / 8 ≤ ∑ i, profile (gridAngle J i + r) * ‖u i‖^2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hs : (n:ℝ) = 4*k*J := by exact_mod_cast side
  have a : 24*(k:ℝ)*C ≤ n := by
    nlinarith only [hs, mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (α := ℝ) k)]
  exact captured first u T iso hn hC grad _ (fun i => profile_unit _)
    (quarter_cover first k (gridAngle J) (first_phase side) r) a

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.first_power
#print axioms XuGap.MagneticGrid.first_phase
#print axioms XuGap.MagneticGrid.grid_capture
