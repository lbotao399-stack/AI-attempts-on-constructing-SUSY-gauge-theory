import OrderedLinks.Actual

/-! Relate the raw scale t₀ in (10.17) to the normalized t-flow. The same ordered derivative and the same differentiability assertions hold for every raw field with t₀ ≤ t W. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (turn successive regular)
open LocalRows (tau tau_nn)
open Filter Topology

variable {m n P : ℕ} {t t₀ W : ℝ}
    {o : ActualNativeFaceSelectorBall851.Site m}
    {h : Fin n → Link m → Fin 3 → ℝ} {V : Config m}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def normalize (t : ℝ) (h : Fin n → Link m → Fin 3 → ℝ) :=
  fun i e => t⁻¹ • h i e

theorem normalized [NeZero m] (ht : 0 < t) (le : t₀ ≤ t*W)
    (z : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1) (i : Fin n) (e : Link m) :
    ‖normalize t h i e‖ ≤ W*tau P o e.1 := by
  rw [normalize,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht,inv_mul_le_iff₀ ht,
    ← mul_assoc]
  exact (z i e).trans (mul_le_mul_of_nonneg_right le tau_nn)

theorem raw_turn (ht : 0 < t) (i : Fin n) (s : ℝ) (V : Config m) :
    turn t (normalize t h i) s V = turn 1 (h i) s V := by
  funext e
  rw [turn,turn,normalize,one_smul,smul_comm t s,smul_inv_smul₀ ht.ne']

theorem raw_derivative (ht : 0 < t) (g : Config m → F) :
    successive t g (normalize t h) V = successive 1 g h V := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    rw [successive,successive]
    congr 1
    funext s
    rw [raw_turn ht]
    exact ih (h := Fin.tail h)

theorem raw_regular (ht : 0 < t) (g : Config m → F) :
    regular t g (normalize t h) V ↔ regular 1 g h V := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    rw [regular,regular]
    simp only [show Fin.tail (normalize t h) = normalize t (Fin.tail h) from rfl,
      raw_turn ht,raw_derivative ht,ih]

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.normalize
#print axioms XuGap.WindowLog.normalized
#print axioms XuGap.WindowLog.raw_turn
#print axioms XuGap.WindowLog.raw_derivative
#print axioms XuGap.WindowLog.raw_regular
