import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Finite algebra for marked, held-U cutoff products.  The inputs below
are ordinary ordered derivatives in distinct test directions (so the
Leibniz assignments include their multiplicities).  Actual smooth
derivative identification, Clutch/Brush estimates, and primitive integral
receipts are supplied analytically; they are not silently assumed to be
theorems of this finite algebra. -/
namespace MarkedGermJets
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def assigned (k : ℕ) (g : Fin k → ι) (i : ι) : Finset (Fin k) :=
  Finset.univ.filter (fun j => g j = i)

/-- Leibniz derivative of a finite product, expressed by assigning each
distinct direction once to a single factor. No exponential in the number
of original factors occurs merely from distributing finitely many tests. -/
def productJet (k : ℕ) (J : ι → Finset (Fin k) → ℂ) : ℂ :=
  ∑ g : Fin k → ι, ∏ i, J i (assigned k g i)

theorem assign_fiber_powers (k : ℕ) (g : Fin k → ι) (D : ι → ℝ) :
    (∏ i, D i ^ (assigned k g i).card) = ∏ j, D (g j) := by
  unfold assigned
  simp_rw [← Finset.prod_const]
  exact Finset.prod_fiberwise' Finset.univ g D

/-- Product of normalized k-jet prices b_i D_i^k; the combinatorial
factor is exactly (sum D_i)^k, not |ι|^k times an uncharged maximum
unless that weaker bound is explicitly used. -/
theorem ordered_product_jet_bound (k : ℕ) (J : ι → Finset (Fin k) → ℂ)
    (b D : ι → ℝ)
    (hJ : ∀ i s, ‖J i s‖ ≤ b i * D i ^ s.card) :
    ‖productJet k J‖ ≤ (∏ i, b i) * (∑ i, D i)^k := by
  unfold productJet
  calc
    _ ≤ ∑ g : Fin k → ι, ‖∏ i, J i (assigned k g i)‖ := norm_sum_le _ _
    _ ≤ ∑ g : Fin k → ι, (∏ i, b i) * ∏ j, D (g j) := by
      apply Finset.sum_le_sum
      intro g _
      rw [Complex.norm_prod, ← assign_fiber_powers k g D, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hJ i _)
    _ = _ := by rw [← Finset.mul_sum, ← Fintype.sum_pow]

omit [DecidableEq ι] in
/-- On a bounded-order product a support-size sum of normalized
increment prices costs only its k-th power. -/
theorem finite_support_polynomial (D : ι → ℝ) (M c A : ℝ) (k : ℕ)
    (hA : 0 ≤ A) (hD0 : ∀ i, 0 ≤ D i) (hD : ∀ i, D i ≤ A)
    (hcard : (Fintype.card ι : ℝ) ≤ M*c) :
    (∑ i, D i)^k ≤ (M*c*A)^k := by
  have hsum : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD0 i
  apply pow_le_pow_left₀ hsum _ k
  calc
    _ ≤ ∑ i : ι, A := Finset.sum_le_sum fun i _ => hD i
    _ = (Fintype.card ι : ℝ)*A := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hA

omit [DecidableEq ι] in
/-- Warm powers survive multiplication even when all derivative
allocations are retained. -/
theorem warm_grade_factor (b : ι → ℝ) (g : ι → ℕ) (t : ℝ) :
    (∏ i, b i * t ^ g i) = (∏ i, b i) * t ^ (∑ i, g i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem warm_ordered_product (k : ℕ) (J : ι → Finset (Fin k) → ℂ)
    (b D : ι → ℝ) (g : ι → ℕ) (t : ℝ)
    (hJ : ∀ i s, ‖J i s‖ ≤ (b i * t ^ g i) * D i ^ s.card) :
    ‖productJet k J‖ ≤ ((∏ i, b i) * t ^ (∑ i, g i)) * (∑ i, D i)^k := by
  simpa only [warm_grade_factor] using
    ordered_product_jet_bound k J (fun i => b i * t ^ g i) D hJ

/-- A guard that has zero value and every tested derivative zero
annihilates the whole product jet, even when directions could be sent
to any other factor. This is stronger than just inspecting order zero. -/
theorem product_jet_zero_of_guard (k : ℕ) (J : ι → Finset (Fin k) → ℂ)
    (e : ι) (he : ∀ s, J e s = 0) :
    productJet k J = 0 := by
  unfold productJet
  apply Finset.sum_eq_zero
  intro a _
  exact Finset.prod_eq_zero (Finset.mem_univ e) (he _)

/-- Plateau jets: smoothness of the actual χ provides vanishing derivatives
on its constant parts, including boundary by continuity. Algebraic
consequence: any nonzero evaluated derivative of order k lies below
the outer cutoff, and a positive-order derivative lies above inner. -/
theorem nonzero_plateau_jet (q v : ℝ) (k : ℕ)
    (houter : 4 ≤ q → v = 0)
    (hinner : q ≤ 1 → 0 < k → v = 0) (hn : v ≠ 0) :
    q < 4 ∧ (0 < k → 1 < q) := by
  constructor
  · exact lt_of_not_ge (fun h => hn (houter h))
  · intro hk
    exact lt_of_not_ge (fun h => hn (hinner h hk))

/-- For the actual q=||u||²/(2at)², q<4 is the strict 4at cutoff;
q≤1 is the original 2at plateau.  The held-U patch radius is 8at. -/
theorem cutoff_margin (a t u v : ℝ)
    (ha : 0 < a) (ht : 0 < t) (hu : 0 ≤ u) (_hv : 0 ≤ v)
    (hq : u^2 / (2*a*t)^2 < 4) (hstep : v ≤ 4*a*t) :
    u < 4*a*t ∧ u+v < 8*a*t := by
  have hpos : 0 < 2*a*t := by positivity
  have hs : u^2 < 4*(2*a*t)^2 := (div_lt_iff₀ (pow_pos hpos 2)).1 hq
  have hsq : u^2 < (4*a*t)^2 := by nlinarith
  have hab : u < 4*a*t := (sq_lt_sq₀ hu (by positivity : 0 ≤ 4*a*t)).1 hsq
  constructor
  · exact hab
  · linarith

theorem inner_plateau (a t u : ℝ)
    (ha : 0 < a) (ht : 0 < t) (hu : 0 ≤ u) (h : u ≤ 2*a*t) :
    u^2/(2*a*t)^2 ≤ 1 := by
  have hpos : 0 < 2*a*t := by positivity
  apply (div_le_iff₀ (pow_pos hpos 2)).2
  simpa using (sq_le_sq₀ hu hpos.le).2 h

section SquareNorm
variable {α : Type*} [Fintype α]

/-- Exact finite real square-norm variation. Its linear coefficient
is the factor 2 dot(u,v), not a derivative of a nonsmooth norm. -/
theorem squared_norm_variation (u v : α → ℝ) (s : ℝ) :
    (∑ i, (u i+s*v i)^2) - ∑ i, (u i)^2 =
      2*s*(∑ i, u i*v i) + s^2*(∑ i, (v i)^2) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Real dot-product Cauchy bound with externally supplied Euclidean
norm prices; no square root or arbitrary Pi norm is introduced. -/
theorem dot_abs_bound (u v : α → ℝ) (U V : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu : (∑ i, (u i)^2) ≤ U^2) (hv : (∑ i, (v i)^2) ≤ V^2) :
    |∑ i, u i*v i| ≤ U*V := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hU hV)).1
  rw [sq_abs]
  calc
    _ ≤ (∑ i, (u i)^2)*(∑ i, (v i)^2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ U^2*V^2 := mul_le_mul hu hv
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

/-- Normalize the square-norm first derivative by the square of the
actual inner-share radius. On the active 4at region this yields
2V/(at). Here V is a bound for the tested held-U increment. -/
theorem normalized_square_gradient (u v : α → ℝ) (a t V : ℝ)
    (ha : 0 < a) (ht : 0 < t) (hV : 0 ≤ V)
    (hu : (∑ i, (u i)^2) ≤ (4*a*t)^2)
    (hv : (∑ i, (v i)^2) ≤ V^2) :
    |(2*(∑ i, u i*v i))/(2*a*t)^2| ≤ 2*V/(a*t) := by
  have hpos : 0 < 2*a*t := by positivity
  have hat : 0 < a*t := mul_pos ha ht
  have hdot := dot_abs_bound u v (4*a*t) V (by positivity) hV hu hv
  rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), abs_of_nonneg (sq_nonneg (2*a*t))]
  apply (div_le_iff₀ (pow_pos hpos 2)).2
  calc
    _ ≤ 2*((4*a*t)*V) := mul_le_mul_of_nonneg_left hdot (by norm_num)
    _ = _ := by field_simp [ha.ne', ht.ne']; ring

/-- Complete ordered square-norm derivative algebra.  Allocate each
distinct direction to one of the two inner-product factors, then apply
the Euclidean Cauchy bound.  This keeps the mixed higher-order terms. -/
theorem square_norm_ordered_jet (k : ℕ) (U : Finset (Fin k) → α → ℝ)
    (b D : ℝ) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hU : ∀ s, (∑ i, (U s i)^2) ≤ (b*D^s.card)^2) :
    |∑ g : Fin k → Bool, ∑ i,
      U (assigned k g false) i * U (assigned k g true) i| ≤ b^2*(2*D)^k := by
  have ht (g : Fin k → Bool) :
      |∑ i, U (assigned k g false) i * U (assigned k g true) i| ≤ b^2*D^k := by
    have hf := assign_fiber_powers k g (fun _ : Bool => D)
    simp only [Fintype.prod_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hf
    calc
      _ ≤ (b*D^(assigned k g false).card)*(b*D^(assigned k g true).card) :=
        dot_abs_bound _ _ _ _ (mul_nonneg hb (pow_nonneg hD _))
          (mul_nonneg hb (pow_nonneg hD _)) (hU _) (hU _)
      _ = b^2*(D^(assigned k g true).card*D^(assigned k g false).card) := by ring
      _ = _ := by rw [hf]
  calc
    _ ≤ ∑ g : Fin k → Bool, |∑ i,
      U (assigned k g false) i * U (assigned k g true) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g : Fin k → Bool, b^2*D^k :=
      Finset.sum_le_sum fun g _ => ht g
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, mul_pow]
      norm_num
      ring

theorem normalized_square_ordered_jet (k : ℕ)
    (U : Finset (Fin k) → α → ℝ) (a t D : ℝ)
    (ha : 0 < a) (ht : 0 < t) (hD : 0 ≤ D)
    (hU : ∀ s, (∑ i, (U s i)^2) ≤ (4*a*t*D^s.card)^2) :
    |(∑ g : Fin k → Bool, ∑ i,
      U (assigned k g false) i * U (assigned k g true) i)/(2*a*t)^2|
        ≤ 4*(2*D)^k := by
  have hp : 0 < 2*a*t := by positivity
  rw [abs_div, abs_of_nonneg (sq_nonneg (2*a*t))]
  apply (div_le_iff₀ (pow_pos hp 2)).2
  calc
    _ ≤ (4*a*t)^2*(2*D)^k :=
      square_norm_ordered_jet k U (4*a*t) D (by positivity) hD hU
    _ = _ := by ring

#print axioms square_norm_ordered_jet
#print axioms normalized_square_ordered_jet

#print axioms squared_norm_variation
#print axioms dot_abs_bound
#print axioms normalized_square_gradient
end SquareNorm

/-- Bound an already identified finite set-partition chain-rule sum:
the total block cardinality is k and the number of blocks is at most k.
The cardinality of S is a fixed-order Bell-number allowance; it is
independent of geometric support size. -/
theorem partition_chain_bound {π : Type*} (k : ℕ) (S : Finset π)
    (blocks : π → Finset (Finset (Fin k)))
    (q : Finset (Fin k) → ℂ) (psi : ℕ → ℂ) (M Q D : ℝ)
    (hM : 0 ≤ M) (hQ : 1 ≤ Q) (hD : 0 ≤ D)
    (hcard : ∀ p ∈ S, (blocks p).card ≤ k)
    (hsize : ∀ p ∈ S, (∑ s ∈ blocks p, s.card) = k)
    (hq : ∀ s, ‖q s‖ ≤ Q*D^s.card)
    (hpsi : ∀ n, n ≤ k → ‖psi n‖ ≤ M) :
    ‖∑ p ∈ S, psi (blocks p).card * ∏ s ∈ blocks p, q s‖ ≤
      (S.card : ℝ)*M*(Q*D)^k := by
  have hterm (p : π) (hp : p ∈ S) :
      ‖psi (blocks p).card * ∏ s ∈ blocks p, q s‖ ≤ M*(Q*D)^k := by
    rw [Complex.norm_mul, Complex.norm_prod]
    calc
      _ ≤ M*∏ s ∈ blocks p, Q*D^s.card := mul_le_mul
        (hpsi _ (hcard p hp)) (Finset.prod_le_prod₀
          (fun s _ => norm_nonneg _) (fun s _ => hq s))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM
      _ = M*(Q^(blocks p).card*D^k) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, hsize p hp]
      _ ≤ M*(Q^k*D^k) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ (hcard p hp)) (pow_nonneg hD _)) hM
      _ = _ := by rw [mul_pow]
  calc
    _ ≤ ∑ p ∈ S, ‖psi (blocks p).card * ∏ s ∈ blocks p, q s‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, M*(Q*D)^k := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

#print axioms partition_chain_bound

#print axioms assign_fiber_powers
#print axioms ordered_product_jet_bound
#print axioms finite_support_polynomial
#print axioms warm_grade_factor
#print axioms warm_ordered_product
#print axioms product_jet_zero_of_guard
#print axioms nonzero_plateau_jet
#print axioms cutoff_margin
#print axioms inner_plateau
end MarkedGermJets
