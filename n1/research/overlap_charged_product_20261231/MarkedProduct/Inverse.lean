import MarkedProduct.Placement

/-! On the sum of the two charged mass vectors the inverse transport can be evaluated without any inverse on the odd vector. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def back (T : ℕ → V →ₗ[ℂ] V) (e : V) : ℕ → V
  | 0 => e
  | j+1 => T j (back T e j)

def Aligned (T : ℕ → V →ₗ[ℂ] V) (e : V) (v : ℕ → ℝ) (L : ℝ) (q : ℕ) : Prop :=
  ∀ j < q, (v j : ℂ) • T j e = (L:ℂ)^3 • e

theorem aligned_of_left {M T : ℕ → V →ₗ[ℂ] V} {e : V} {v : ℕ → ℝ} {L : ℝ} {q : ℕ}
    (act : ∀ j < q, (L:ℂ)^3 • M j e = (v j:ℂ) • e)
    (left : ∀ j < q, T j (M j e) = e) : Aligned T e v L q := by
  intro j h
  have u := congrArg (T j) (act j h)
  rw [map_smul,map_smul,left j h] at u
  exact u.symm

theorem backward {T : ℕ → V →ₗ[ℂ] V} {e : V} {v : ℕ → ℝ} {L : ℝ} {q : ℕ}
    (h : Aligned T e v L q) :
    (first v q : ℂ) • back T e q = ((L:ℂ)^q)^3 • e := by
  induction q with
  | zero => simp [back, first]
  | succ q ih =>
    have y : first v (q+1) = first v q * v q := Finset.prod_range_succ v q
    rw [back,y,Complex.ofReal_mul,mul_comm, mul_smul, ← map_smul,
      ih (fun j p => h j (Nat.lt_succ_of_lt p)),map_smul,smul_comm (v q:ℂ),
      h q (Nat.lt_succ_self q),smul_smul,pow_succ (L:ℂ) q,mul_pow]

def level (a L : ℝ) (q : ℕ) (T : ℕ → V →ₗ[ℂ] V) (e : V) : V :=
  (((a:ℂ)/(L:ℂ)^q)^4) • back T e q

theorem on_level {T : ℕ → V →ₗ[ℂ] V} {e : V} {v : ℕ → ℝ} {L : ℝ} {q : ℕ}
    (h : Aligned T e v L q) (a : ℝ) (p : 0 < L) :
    (first v q:ℂ) • level a L q T e = ((a:ℂ)^4/(L:ℂ)^q) • e := by
  rw [level,smul_comm (first v q:ℂ),backward h,smul_smul]
  have g : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  congr 1
  field_simp
  ring

theorem both_sides {T : ℕ → V →ₗ[ℂ] V} {e : V} {v : ℕ → ℝ} {L : ℝ} {q : ℕ}
    (h : Aligned T e v L q) (a : ℝ) (p : 0 < L)
    (F : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) :
    (first v q:ℂ)^2 * F (level a L q T e) (level a L q T e) =
      ((a:ℂ)^4/(L:ℂ)^q)^2 * F e e := by
  have b := on_level h a p
  have t := congrArg (fun x => F x x) b
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← sq] at t
  exact t

end MarkedProduct

#print axioms MarkedProduct.aligned_of_left
#print axioms MarkedProduct.backward
#print axioms MarkedProduct.on_level
#print axioms MarkedProduct.both_sides
