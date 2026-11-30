import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace StaticHeldUnionCovariance

/-- Pair conditional decomposition: integrate both independent good
copies, then retain the held conditional mean differences. -/
theorem pair_conditional (f1 f2 g1 g2 e1 e2 : ℝ) :
    e1+e2-f1*g2-f2*g1 =
    (e1-f1*g1)+(e2-f2*g2)+(f1-f2)*(g1-g2) := by ring

/-- Mixed derivative covariance budget after harmonic convolution. -/
theorem normalizer_mix (beta K E Cov : ℝ) (h1 : |E|≤K*beta)
    (h2 : |Cov|≤K*beta) : |(-E)+Cov|≤2*K*beta := by
  calc
    |(-E)+Cov| ≤ |-E|+|Cov| := abs_add_le ..
    _ = |E|+|Cov| := by rw [abs_neg]
    _≤_ := by linarith

/-- Rectangular oscillation sums over shell replacements. -/
theorem radial_telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f (k+1)-f k) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem radial_abs_bound (f b : ℕ → ℝ) (n : ℕ)
    (h : ∀ k∈Finset.range n, |f (k+1)-f k|≤b k) :
    |f n-f 0|≤∑ k ∈ Finset.range n,b k := by
  rw [← radial_telescope f n]
  calc
    _≤∑ k ∈ Finset.range n, |f (k+1)-f k| := Finset.abs_sum_le_sum_abs ..
    _≤_ := Finset.sum_le_sum h

/-- Conditional activation bound is deterministic given the held
environment; multiplying by unconditional occupancy probability
does not assert its conditional rarity. -/
theorem occupation_activation (path occ p q : ℝ)
    (_hocc : 0≤occ) (hp : 0≤p)
    (hpath : path≤p*occ) (hq : occ≤q) :
    path≤p*q := hpath.trans (mul_le_mul_of_nonneg_left hq hp)

/-- Path exponential reserve along an actual metric chain. -/
theorem connector_exp (xi d1 d2 d : ℝ)
    (hxi : 0≤xi) (hd : d≤d1+d2) :
    Real.exp (-xi*d1)*Real.exp (-xi*d2)≤Real.exp (-xi*d) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hd hxi]

/-- Rooting two tails near their original support after support inflation. -/
theorem radial_sep (xi d r s delta : ℝ) (hxi : 0≤xi) (h : d-r-s≤delta) :
    Real.exp (-xi*delta)≤Real.exp (-xi*d)*Real.exp (xi*(r+s)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left h hxi]

/-- Native cover exponential weight consumes the connector reserve once. -/
theorem cover_payment (w xi B c c1 c2 d : ℝ)
    (hw : 0≤w) (_hB : 0<B) (h : c≤c1+c2+2+d/B) :
    Real.exp (w*c)*Real.exp (-xi*d) ≤
      Real.exp (w*(c1+c2+2))*Real.exp (-(xi-w/B)*d) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left h hw
  have he : w*(d/B)=w/B*d := by ring
  nlinarith

/-- Fixed-grade MST longest edge pays total tree length divided by
the number of tree edges; no all-order radius conclusion. -/
theorem mst_rate (xi D total n : ℝ) (hxi : 0≤xi) (hn : 0<n)
    (h : total≤n*D) :
    Real.exp (-xi*D)≤Real.exp (-xi*total/n) := by
  apply Real.exp_le_exp.mpr
  have ht : total/n≤D := (div_le_iff₀ hn).2 (by nlinarith)
  have hm := mul_le_mul_of_nonneg_left ht hxi
  calc
    -xi*D = -(xi*D) := by ring
    _ ≤ -(xi*(total/n)) := neg_le_neg hm
    _ = -xi*total/n := by ring

#print axioms pair_conditional
#print axioms normalizer_mix
#print axioms radial_telescope
#print axioms radial_abs_bound
#print axioms occupation_activation
#print axioms connector_exp
#print axioms radial_sep
#print axioms cover_payment
#print axioms mst_rate

end StaticHeldUnionCovariance
