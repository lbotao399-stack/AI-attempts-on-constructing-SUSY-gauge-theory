import MarkedProduct.Inverse
import MarkedProduct.Index

/-! Remove the mesh from the normalized two-slot measurement. The physical ratio rho always lies in (1/L, 1] on this grid. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def fraction (a L r : ℝ) (q : ℕ) : ℝ := r / spacing a L q

theorem fraction_range {a L r : ℝ} {q : ℕ}
    (p : 0 < a) (t : 1 < L) (v : spacing a L (q+1) < r ∧ r ≤ spacing a L q) :
    1/L < fraction a L r q ∧ fraction a L r q ≤ 1 := by
  have w := zero_lt_one.trans t
  have z : 0 < spacing a L q := div_pos p (pow_pos w q)
  rw [fraction,lt_div_iff₀ z,div_le_one z]
  have y : (1/L) * spacing a L q = spacing a L (q+1) := by
    rw [spacing,spacing,pow_succ,div_mul_div_comm,one_mul,mul_comm L]
  exact ⟨y.trans_lt v.1,v.2⟩

theorem normalized {a L r mesh : ℝ} {q : ℕ}
    (p : 0 < a) (t : 0 < L) (d : 0 < mesh) (w : 0 < r)
    {x y u : ℂ} (e : u^2 * ((r:ℂ)^2 * x) = ((a:ℂ)^4/(L:ℂ)^q)^2 * y) :
    u^2 * x = ((a:ℂ)^6/(mesh:ℂ)^4) *
      ((mesh:ℂ)^4 * y / (fraction a L r q:ℂ)^2) := by
  have a' := Complex.ofReal_ne_zero.mpr p.ne'
  have L' := Complex.ofReal_ne_zero.mpr t.ne'
  have h' := Complex.ofReal_ne_zero.mpr d.ne'
  have r' := Complex.ofReal_ne_zero.mpr w.ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 r')
  rw [mul_left_comm,e,fraction,spacing,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_pow]
  field_simp
  ring

theorem at_level {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : ℕ → V →ₗ[ℂ] V} {e : V} {v : ℕ → ℝ} {a L mesh r : ℝ} {q : ℕ}
    (p : 0 < a) (t : 0 < L) (d : 0 < mesh) (w : 0 < r)
    (h : Aligned T e v L q) {F : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {x : ℂ}
    (y : (r:ℂ)^2 * x = F (level a L q T e) (level a L q T e)) :
    (first v q:ℂ)^2 * x = ((a:ℂ)^6/(mesh:ℂ)^4) *
      ((mesh:ℂ)^4 * F e e / (fraction a L r q:ℂ)^2) :=
  normalized p t d w (by rw [y]; exact both_sides h a t F)

end MarkedProduct

#print axioms MarkedProduct.fraction_range
#print axioms MarkedProduct.normalized
#print axioms MarkedProduct.at_level
