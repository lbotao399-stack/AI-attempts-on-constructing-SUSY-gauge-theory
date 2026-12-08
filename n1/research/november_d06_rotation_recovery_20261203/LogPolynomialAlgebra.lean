import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite/scalar algebra for the positive log-polynomial representative.
No gauge integration, Pfaffian comass theorem, analytic tail, or continuum
statement is formalized by these receipts. -/
open scoped BigOperators
namespace D06.Round77

theorem clipped_bound {ι : Type*} (S : Finset ι) (s : ι → ℝ) (u : ℝ)
    (cut : ι → Bool) (hu : 0≤u) (hs : ∀ i ∈ S, 0≤s i) :
    (∏ i ∈ S, if cut i then u else s i) ≤ ∏ i ∈ S, max (s i) u := by
  apply Finset.prod_le_prod₀
  · intro i hi
    split
    · exact hu
    · exact hs i hi
  · intro i _
    split
    · exact le_max_right _ _
    · exact le_max_left _ _

/-- A sorted prefix realizing the clipping threshold gives equality. -/
theorem clipped_prefix_exact (n k : ℕ) (s : ℕ → ℝ) (u : ℝ)
    (hlo : ∀ i : ℕ, i < n → i < k → s i ≤ u) (hhi : ∀ i : ℕ, i < n → k ≤ i → u ≤ s i) :
    (∏ i ∈ Finset.range n, if i<k then u else s i) =
      ∏ i ∈ Finset.range n, max (s i) u := by
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : i<k
  · simpa [h] using (max_eq_right (hlo i (Finset.mem_range.mp hi) h)).symm
  · simpa [h] using (max_eq_left (hhi i (Finset.mem_range.mp hi) (Nat.le_of_not_gt h))).symm

noncomputable def logPoly (C b t : ℝ) (d : ℕ) : ℝ :=
  C-∑ j ∈ Finset.range d, (1-t/b)^(j+1)/((j:ℝ)+1)

theorem logPoly_monotone (C b t v : ℝ) (d : ℕ)
    (hb : 0<b) (_ht : 0≤t) (htv : t≤v) (hv : v≤b) :
    logPoly C b t d ≤ logPoly C b v d := by
  unfold logPoly
  have hqv : 0≤1-v/b := sub_nonneg.mpr ((div_le_one hb).2 hv)
  have hq : 1-v/b ≤ 1-t/b :=
    sub_le_sub_left (div_le_div_of_nonneg_right htv hb.le) 1
  have hs : (∑ j ∈ Finset.range d, (1-v/b)^(j+1)/((j:ℝ)+1)) ≤
      ∑ j ∈ Finset.range d, (1-t/b)^(j+1)/((j:ℝ)+1) :=
    Finset.sum_le_sum (fun j _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hqv hq _)
        (by positivity : 0≤(j:ℝ)+1))
  linarith

/-- Division-free geometric derivative multiplication identity. -/
theorem geom_telescopes (q : ℝ) (d : ℕ) :
    (1-q)*(∑ j ∈ Finset.range d, q^j) = 1-q^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem derivative_multiply (b t : ℝ) (d : ℕ) (_hb : b≠0) :
    t*((1/b)*∑ j ∈ Finset.range d, (1-t/b)^j) = 1-(1-t/b)^d := by
  calc
    _ = (1-(1-t/b))*(∑ j ∈ Finset.range d, (1-t/b)^j) := by
      ring
    _ = _ := geom_telescopes _ _

/-- A finite tail bound, no invocation of convergence of the infinite series. -/
theorem finite_tail (q : ℝ) (d n : ℕ) (hq : 0≤q) (hq1 : q<1) :
    (∑ j ∈ Finset.range n, q^(d+1+j)/((d:ℝ)+1+(j:ℝ))) ≤
      q^(d+1)/(((d:ℝ)+1)*(1-q)) := by
  have hd : 0 < (d:ℝ)+1 := by positivity
  have hgeom : (∑ j ∈ Finset.range n, q^j) ≤ 1/(1-q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq1)).2
    rw [mul_comm, geom_telescopes]
    linarith [pow_nonneg hq n]
  calc
    _ ≤ ∑ j ∈ Finset.range n, q^(d+1+j)/((d:ℝ)+1) := by
      apply Finset.sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_left (pow_nonneg hq _) hd
        (by linarith [Nat.cast_nonneg (α:=ℝ) j] : (d:ℝ)+1 ≤ (d:ℝ)+1+(j:ℝ))
    _ = (q^(d+1)/((d:ℝ)+1))*(∑ j ∈ Finset.range n, q^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ ≤ (q^(d+1)/((d:ℝ)+1))*(1/(1-q)) :=
      mul_le_mul_of_nonneg_left hgeom (div_nonneg (pow_nonneg hq _) hd.le)
    _ = _ := by
      field_simp [ne_of_gt hd, ne_of_gt (sub_pos.mpr hq1)]

/-- Ordered finite telescope, valid in a noncommutative ring. -/
def diffWord {R : Type*} [Ring R] (A B : R) : ℕ → R
  | 0 => 0
  | n+1 => diffWord A B n * B + A^n*(A-B)

theorem diffWord_eq {R : Type*} [Ring R] (A B : R) (n : ℕ) :
    diffWord A B n = A^n-B^n := by
  induction n with
  | zero => simp [diffWord]
  | succ n ih =>
    rw [diffWord,ih,pow_succ,pow_succ]
    noncomm_ring

theorem square_perturb {R : Type*} [Ring R] [StarRing R] (D Δ : R) :
    star (D+Δ)*(D+Δ)-star D*D =
      star D*Δ+star Δ*D+star Δ*Δ := by
  simp only [star_add]
  noncomm_ring

/-- A single cyclic trace term in a derivative of an ordered power. -/
theorem cyclic_insert {R : Type*} [Monoid R] {V : Type*}
    (tr : R → V) (htr : ∀ A B, tr (A*B)=tr (B*A))
    (A B : R) (i j : ℕ) :
    tr (A^i*B*A^j) = tr (B*A^(i+j)) := by
  rw [mul_assoc, htr (A^i) (B*A^j), mul_assoc, ←pow_add]
  rw [Nat.add_comm]

#print axioms clipped_bound
#print axioms clipped_prefix_exact
#print axioms logPoly_monotone
#print axioms geom_telescopes
#print axioms derivative_multiply
#print axioms finite_tail
#print axioms diffWord_eq
#print axioms square_perturb
#print axioms cyclic_insert
end D06.Round77
