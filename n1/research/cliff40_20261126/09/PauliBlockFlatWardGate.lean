import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/- Finite reductions for the actual Pauli-block gate. The physical clover
   rank, forest slice, Majorana block norm, and native raw geometry are
   source-pinned analytic inputs. -/
namespace PauliBlockFlatWardGate
open scoped BigOperators

/-- A scalar intracell Gram term cannot cancel both eigenvalues of the
    genuine nontrivial Wilson spatial hop projector. -/
theorem projector_scalar_lower (t : ℝ) : (1:ℝ)/2 ≤ max |t| |t-1| := by
  have h : (1:ℝ) ≤ |t|+|t-1| := by
    have hh := abs_sub_le t 0 (t-1)
    have hw : t-(t-1)=1 := by ring
    simpa [hw,abs_neg,abs_sub_comm 1 t] using hh
  linarith [le_max_left |t| |t-1|, le_max_right |t| |t-1|]

/-- A real nonnegative column of at most N block amplitudes with total
    at least epsilon must contain one block at least epsilon/N. -/
theorem local_block_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (N e : ℝ) (hN : 0<N) (he : 0<e) (hcard : (S.card:ℝ)≤N)
    (hs : e≤∑ i ∈ S, f i) : ∃ i ∈ S, e/N≤f i := by
  classical
  by_contra hn
  push Not at hn
  have hne : S.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hs
    linarith
  have hlt : ∑ i ∈ S, f i < ∑ _i ∈ S, e/N :=
    Finset.sum_lt_sum_of_nonempty hne hn
  have hc : ∑ _i ∈ S, e/N = (S.card:ℝ)*(e/N) := by simp [nsmul_eq_mul]
  have hd : 0≤e/N := div_nonneg he.le hN.le
  have hmul := mul_le_mul_of_nonneg_right hcard hd
  have hcancel : N*(e/N)=e := by field_simp
  rw [hc] at hlt
  rw [hcancel] at hmul
  linarith

/-- A repeated even central exterior monomial has square zero, independently
    of all multiplying noncommuting field matrices. -/
theorem repeat_central {R : Type*} [Ring R] (u W T : R)
    (hc : W*u=u*W) (hn : u*u=0) : u*W*u*T=0 := by
  rw [mul_assoc u W u,hc,← mul_assoc u u W,hn,zero_mul,zero_mul]

/-- Removing one actual witnessed positive zero word before the supremum
    really subtracts its price from the unrestricted row sum. -/
theorem remove_one_weight {ι : Type*} [DecidableEq ι] (S U : Finset ι)
    (a : ι) (w : ι → ℝ) (ha : a∈S) (hU : U⊆S.erase a)
    (hw : ∀ i∈S, 0≤w i) :
    (∑ i∈U, w i) + w a ≤ ∑ i∈S, w i := by
  have hS : ∑ i∈U,w i ≤ ∑ i∈S.erase a,w i :=
    Finset.sum_le_sum_of_subset_of_nonneg hU (fun i hi _ => hw i (Finset.mem_of_mem_erase hi))
  have he : (∑ i∈S.erase a,w i)+w a=∑ i∈S,w i :=
    Finset.sum_erase_add _ _ ha
  linarith

variable {ι : Type*} [Fintype ι]
/-- A nonnegative path transfer, one edge per step. Its matrix entry can
    already be a sum over actual original coefficient labels. -/
def budget (w : ι→ι→ℝ) : ℕ → ι → ℝ
  | 0, _ => 1
  | n+1, x => ∑ y, w x y * budget w n y

theorem row_power_bound (w : ι→ι→ℝ) (q : ℝ) (hq : 0≤q)
    (hw : ∀ x y, 0≤w x y) (hr : ∀ x, ∑ y,w x y≤q)
    (n : ℕ) (x : ι) : budget w n x≤q^n := by
  induction n generalizing x with
  | zero => simp [budget]
  | succ n ih =>
    rw [budget,pow_succ']
    calc
      _ ≤ ∑ y,w x y*q^n :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ih y) (hw x y))
      _ = (∑ y,w x y)*q^n := by rw [Finset.sum_mul]
      _ ≤ q*q^n := mul_le_mul_of_nonneg_right (hr x) (pow_nonneg hq _)

omit [Fintype ι] in
/-- The concrete strictly positive discarded candidate produces the four-step
    strict sufficient gap even when the one-step bound equals one. -/
theorem four_gap (q c Q P : ℝ) (_h0 : 0≤c) (hP : P+c^4≤Q) (hQ : Q≤q^4) :
    P≤q^4-c^4 := by linarith

omit [Fintype ι] in
theorem at_one_strict (c : ℝ) (hc : 0<c) : (1:ℝ)^4-c^4<1 := by
  have h := pow_pos hc 4
  norm_num
  linarith

omit [Fintype ι] in
/-- The finite block product of two nonnegative approximation bounds:
    exact telescoping, not a post-collected cancellation. -/
theorem product_tail_step (a b c d e C : ℝ) (_he : 0≤e)
    (ha : 0≤a) (_hb : 0≤b) (_hc : 0≤c) (hd : 0≤d)
    (hC : a≤C) (hD : d≤C) (h1 : |a-b|≤e) (h2 : |c-d|≤e) :
    |a*c-b*d|≤2*C*e := by
  have hA : |a*(c-d)|≤C*e := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul hC h2 (abs_nonneg _) (ha.trans hC)
  have hB : |(a-b)*d|≤C*e := by
    rw [abs_mul,abs_of_nonneg hd]
    simpa only [mul_comm] using (mul_le_mul h1 hD hd _he) 
  calc
    _ = |a*(c-d)+(a-b)*d| := by congr 1; ring
    _ ≤ |a*(c-d)|+|(a-b)*d| := abs_add_le _ _
    _ ≤ _ := by linarith

omit [Fintype ι] in
/-- Exact block factor algebra. A finite remainder inverse of the block
    power gives both sides of the original inverse when the residue
    commutes with the original factor, as for any polynomial in K. -/
theorem block_inverse {R : Type*} [Ring R] (A S Q T : R)
    (h1 : A*S=Q) (h2 : S*A=Q) (hl : Q*T=1) (_hr : T*Q=1)
    (hc : A*T=T*A) :
    A*(S*T)=1 ∧ (S*T)*A=1 := by
  constructor
  · rw [←mul_assoc,h1,hl]
  · rw [mul_assoc,←hc,←mul_assoc,h2,hl]

#print axioms projector_scalar_lower
#print axioms local_block_lower
#print axioms repeat_central
#print axioms remove_one_weight
#print axioms row_power_bound
#print axioms four_gap
#print axioms at_one_strict
#print axioms product_tail_step
#print axioms block_inverse
end PauliBlockFlatWardGate
