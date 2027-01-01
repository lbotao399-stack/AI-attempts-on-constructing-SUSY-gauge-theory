import ColumnTwist.FermionRow

/-! A finite bit state followed by any invariant right factor annihilates the two equal types and a single open row. This is an undivided matrix element. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem kill_at (r : State Q) {K M : Mat (State Q)} (k : turn K = K) {z : ℂ}
    (a : turn M = z • M) (e : z ≠ 1) : (M * K) r r = 0 := by
  have q := fixed_read (M * K) r
  rw [map_mul,a,k,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul] at q
  by_contra h
  exact e ((mul_eq_right₀ h).mp q)

theorem sign_square (b : Bool) : sign b * sign b = -1 := by
  cases b <;> simp [sign,Complex.I_mul_I]

theorem vanish_pair (r : State Q) {K : Mat (State Q)} (k : turn K = K)
    (b : Bool) (x y : Q → ℂ) : (row b x * row b y * K) r r = 0 := by
  apply kill_at r k (z := -1) _ (by norm_num)
  rw [map_mul,turn_row,turn_row,smul_mul_smul_comm,sign_square]

theorem vanish_single (r : State Q) {K : Mat (State Q)} (k : turn K = K)
    (b : Bool) (x : Q → ℂ) : (row b x * K) r r = 0 := by
  apply kill_at r k (turn_row b x)
  intro h
  have q := sign_square b
  rw [h,one_mul] at q
  exact (by norm_num : (1:ℂ) ≠ -1) q

theorem two_rows (r : State Q) (x y : Q → ℂ) :
    (row true x * row false y) r r =
      ∑ i, ∑ j, x i * y j * (act true i * act false j) r r := by
  simp only [row,Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_comm

end ColumnTwist

#print axioms ColumnTwist.kill_at
#print axioms ColumnTwist.sign_square
#print axioms ColumnTwist.vanish_pair
#print axioms ColumnTwist.vanish_single
#print axioms ColumnTwist.two_rows
