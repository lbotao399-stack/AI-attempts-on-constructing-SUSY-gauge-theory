import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace MarkedQNativeRemainder
open scoped BigOperators

/-- Actual odd infinitesimal shared across all contact labels: a second
marked factor vanishes, before any probabilistic factorization. -/
theorem theta_collision {R : Type*} [Ring R] (theta x y : R)
    (ht : theta*theta=0) (hx : x*theta=-(theta*x)) :
    (theta*x)*(theta*y)=0 := by
  calc
    _ = theta*(x*theta)*y := by rw [mul_assoc,mul_assoc,←mul_assoc x theta y]
    _ = -(theta*theta)*x*y := by rw [hx,mul_neg]; simp [mul_assoc]
    _ = _ := by rw [ht,neg_zero,zero_mul,zero_mul]

/-- The even marked product is exactly one plus the sum when any two
selected distinct marked terms collide. -/
theorem single_mark_product {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (w : ι→R)
    (h : ∀ i ∈ s, ∀ j ∈ s, i≠j → w i*w j=0) :
    (∏ i ∈ s, (1+w i))=1+∑ i ∈ s,w i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, ∀ j ∈ s, i≠j → w i*w j=0 := by
      intro i hi j hj hij
      exact h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hz : w a*(∑ i ∈ s,w i)=0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i hi
      exact h a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) (by intro he; subst i; exact ha hi)
    rw [Finset.prod_insert ha,ih hs,Finset.sum_insert ha,add_mul,one_mul,mul_add,mul_one,hz,add_zero]
    ring

/-- The actual packet of n typed shares pays the unmarked plus entire
single-mark roster by one product fee, not repeated warning events. -/
theorem packet_fee (n : ℕ) (x : ℝ) (hx : 0≤x) :
    1+(n:ℝ)*x≤(1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0≤(n:ℝ) := by positivity
    have hx2 : 0≤(n:ℝ)*x*x := mul_nonneg (mul_nonneg hn hx) hx
    calc
      _ ≤ (1+(n:ℝ)*x)*(1+x) := by push_cast; nlinarith only [hx2]
      _ ≤ (1+x)^n*(1+x) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by rw [pow_succ]

/-- Proof-only squarefree mark scaling fits a supplied new allowance. -/
theorem proof_mark_margin (G eta : ℝ) (hG : 0≤G) (he : 0<eta) :
    let tau := min 1 (eta/(1+G))
    0<tau ∧ tau≤1 ∧ tau*G≤eta := by
  dsimp
  have hd : 0<1+G := by positivity
  refine ⟨lt_min zero_lt_one (div_pos he hd),min_le_left _ _,?_⟩
  have h := (min_le_right (1:ℝ) (eta/(1+G)))
  have hp := (le_div_iff₀ hd).1 h
  have ht : 0≤min (1:ℝ) (eta/(1+G)) := (lt_min zero_lt_one (div_pos he hd)).le
  nlinarith only [hp,ht]

/-- Actual extra Air reads are a union, not a volume charge per mark. -/
theorem held_union_card {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (old : Finset ι) (s : Finset κ) (reads : κ→Finset ι) (N : ℕ)
    (h : ∀ i ∈ s,(reads i).card≤N) :
    (old∪s.biUnion reads).card≤old.card+N*s.card := by
  calc
    _ ≤ old.card+(s.biUnion reads).card := Finset.card_union_le _ _
    _ ≤ old.card+∑ i ∈ s,(reads i).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ old.card+∑ _i ∈ s,N := Nat.add_le_add_left (Finset.sum_le_sum h) _
    _ = _ := by simp [Nat.mul_comm]

/-- Compose two independent rooted marked-tree reserves and the
port-ownership enlargement, keeping the original mark type. -/
theorem two_stage_mark (G Λ q1 q2 b bbar hit : ℝ)
    (hΛ : 0≤Λ) (hq1 : q1<1) (hq2 : q2<1)
    (h1 : b≤G/(1-q1)^2) (hp : bbar≤Λ*b)
    (h2 : hit≤bbar/(1-q2)^2) :
    hit≤Λ*G/((1-q1)^2*(1-q2)^2) := by
  have hden : 0≤(1-q2)^2 := sq_nonneg _
  calc
    _ ≤ (Λ*b)/(1-q2)^2 := h2.trans (div_le_div_of_nonneg_right hp hden)
    _ ≤ (Λ*(G/(1-q1)^2))/(1-q2)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hΛ) hden
    _ = _ := by
      have hq1n : 1-q1 ≠ 0 := by linarith
      have hq2n : 1-q2 ≠ 0 := by linarith
      field_simp

#print axioms theta_collision
#print axioms single_mark_product
#print axioms packet_fee
#print axioms proof_mark_margin
#print axioms held_union_card
#print axioms two_stage_mark
end MarkedQNativeRemainder
