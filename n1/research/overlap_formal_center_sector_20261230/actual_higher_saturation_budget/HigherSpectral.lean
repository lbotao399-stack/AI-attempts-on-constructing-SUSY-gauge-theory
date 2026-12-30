import MomentEvent

/-! The first two allowed powers of the oriented vacuum polynomial.
The coefficient identity holds on the actual four-seam support. The
integrated inequality takes a quantitative trace lower bound as input. -/
set_option autoImplicit false
set_option maxRecDepth 6500
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open MeasureTheory Polynomial
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Higher1655

/-- In the variable m², the first coefficient is the constant term times w. -/
def FirstCoeff (p : ℂ[X]) (w : ℝ) : Prop := p.coeff 1 = p.coeff 0 * (w : ℂ)

theorem first_mul {p r : ℂ[X]} {u v : ℝ} (hp : FirstCoeff p u)
    (hr : FirstCoeff r v) : FirstCoeff (p * r) (u + v) := by
  have a : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have b : Finset.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
  unfold FirstCoeff at *
  rw [coeff_mul, coeff_mul, a, b]
  simp [hp, hr]
  ring

theorem first_pow {p : ℂ[X]} {u : ℝ} (hp : FirstCoeff p u) (k : ℕ) :
    FirstCoeff (p^k) (k * u) := by
  induction k with
  | zero => simp [FirstCoeff, coeff_one]
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact first_mul ih hp

theorem first_product (s : Finset ℂ) (p : ℂ → ℂ[X]) (w : ℂ → ℝ)
    (hp : ∀ a ∈ s, FirstCoeff (p a) (w a)) :
    FirstCoeff (∏ a ∈ s, p a) (∑ a ∈ s, w a) := by
  induction s using Finset.induction_on with
  | empty => simp [FirstCoeff, coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact first_mul (hp a (Finset.mem_insert_self _ _))
      (ih fun b hb => hp b (Finset.mem_insert_of_mem hb))

theorem first_linear (s : ℝ) (hs : 0 < s) :
    FirstCoeff (C (s : ℂ) + C (1 - (s : ℂ)) * X) ((1 - s) / s) := by
  have nz : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  simp [FirstCoeff]
  rw [mul_comm, div_mul_cancel₀ _ nz]

theorem shift_even (p : ℂ[X]) (r k : ℕ) :
    (X^r * expand ℂ 2 p).coeff (r + k*2) = p.coeff k := by
  rw [Nat.add_comm, coeff_X_pow_mul, coeff_expand_mul (by decide : 0 < 2)]

section Spectrum
variable {I : Type} [Fintype I]

theorem next_power (z : I → ℂ) (hc : ∀ i, (z i).re = Complex.normSq (z i)) :
    (spectralPoly z).coeff (Spectral.multiplicity z 0 / 2 + 2) =
      (spectralPoly z).coeff (Spectral.multiplicity z 0 / 2) *
        ((∑ a ∈ upper z, ((Spectral.multiplicity z a / 2 : ℕ) : ℝ) * ((1 - q a) / q a) : ℝ) : ℂ) := by
  let p := fun a => (C (q a : ℂ) + C (1 - (q a : ℂ)) * X) ^ (Spectral.multiplicity z a / 2)
  let w := fun a => ((Spectral.multiplicity z a / 2 : ℕ) : ℝ) * ((1 - q a) / q a)
  have h := first_product (upper z) p w
    (fun a ha => first_pow (first_linear (q a) (upper_q z hc ha).1) _)
  let r := Spectral.multiplicity z 0 / 2
  let P := ∏ a ∈ upper z, p a
  have he : spectralPoly z = X^r * expand ℂ 2 P := by
    simp only [spectralPoly, P, p, r, map_prod, map_pow, map_add, map_mul, expand_C, expand_X]
  have hz : (spectralPoly z).coeff r = P.coeff 0 := by
    rw [he]
    simpa only [Nat.zero_mul, Nat.add_zero] using shift_even P r 0
  have ho : (spectralPoly z).coeff (r + 2) = P.coeff 1 := by
    rw [he]
    simpa only [Nat.one_mul] using shift_even P r 1
  change (spectralPoly z).coeff (r + 2) = (spectralPoly z).coeff r * _
  rw [ho, hz]
  exact h

end Spectrum

section Trace

/-- Regroup the real trace by conjugate fibers, accounting for the
endpoint at zero separately. The endpoint at one contributes zero. -/
theorem trace_by_fiber {I : Type} [Fintype I] (z : I → ℂ)
    (hc : ∀ i, (z i).re = Complex.normSq (z i))
    (he : ∀ a, Even (Spectral.multiplicity z a))
    (hp : ∀ a, Spectral.multiplicity z (star a) = Spectral.multiplicity z a) :
    ∑ i, (1 - q (z i)) = (Spectral.multiplicity z 0 : ℝ) +
      4 * ∑ a ∈ upper z, ((Spectral.multiplicity z a / 2 : ℕ) : ℝ) * (1 - q a) := by
  have h := congrArg Multiplicative.toAdd
    (regroup z hc hp (fun a => Multiplicative.ofAdd (1 - q a)))
  have hs (a : ℂ) : q ((starRingEnd ℂ) a) = q a := Complex.normSq_conj a
  have h0 : q 0 = 0 := by simp [q]
  have h1 : q 1 = 1 := by simp [q]
  simp [toAdd_prod, toAdd_pow, toAdd_mul, hs, h0, h1, nsmul_eq_mul] at h
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [h, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hf : (Spectral.multiplicity z a : ℝ) =
      ((Spectral.multiplicity z a / 2 : ℕ) : ℝ) * 2 := by
    exact_mod_cast (Nat.div_mul_cancel (even_iff_two_dvd.mp (he a))).symm
  rw [hf]
  ring

variable {N : Side}

/-- Real part of the trace of 1 - D†D on the actual real-frame slot space. -/
def traceDeficit (U : Bkg N) : ℝ :=
  let D := (rotated axes U).overlap
  (1 - star D * D).trace.re

theorem trace_modes (e : Order N) (U : Bkg N) (z : Modes N) (hz : resolves e U z) :
    traceDeficit U = ∑ i, (1 - q (z i)) := by
  have htr (A : Op (Model N)) : (Physical.pull e A).trace = A.trace :=
    Equiv.sum_comp (Physical.index e) (fun i => A i i)
  have sub (A B : Op (Model N)) :
      Physical.pull e (A - B) = Physical.pull e A - Physical.pull e B := rfl
  have rel : traceDeficit U = (1 - star (dir e U) * dir e U).trace.re := by
    dsimp only [traceDeficit, dir]
    rw [← htr, sub, pull_one, ← pull_mul, pull_star]
  obtain ⟨V, hv⟩ := hz
  have gram : star (dir e U) * dir e U =
      V.val * Matrix.diagonal (fun i => star (z i) * z i) * star V.val := by
    nth_rw 2 [hv]
    rw [← mul_assoc, ← mul_assoc, star_action _ V z hv, mul_assoc V.val,
      Matrix.diagonal_mul_diagonal]
  have conj (a : ℂ) : star a * a = (q a : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, q]
  rw [rel, gram, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal, Complex.sub_re, Complex.re_sum]
  simp only [conj, Complex.ofReal_re, Complex.natCast_re, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Trace

section Actual
variable {N : Side} (e : Order N) (U : Bkg N) (cap : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (z : Modes N) (hz : resolves e U z)

def upperDeficit (U : Bkg N) (z : Modes N) : ℝ :=
  ∑ a ∈ upper z, ((kernelDim U a / 2 : ℕ) : ℝ) * (1 - q a)

include cap even hz

theorem trace_sum :
    traceDeficit U = 2 * (zeroPairs U : ℝ) + 4 * upperDeficit U z := by
  obtain ⟨he, hp⟩ := degeneracy e U cap n even z hz
  rw [trace_modes e U z hz, trace_by_fiber z (circle e U cap z hz) he hp]
  simp only [upperDeficit, Spectral.count e U z hz, Spectral.nullity U cap n even,
    Nat.cast_mul, Nat.cast_ofNat]

/-- Exact next coefficient. All denominators are on the open upper arc
and are strictly positive, including on fields with zero modes. -/
theorem next_exact :
    (Spectral.coeffAt e (zeroPairs U + 2) U).re =
      (Spectral.coeffAt e (zeroPairs U) U).re *
        ∑ a ∈ upper z, ((kernelDim U a / 2 : ℕ) : ℝ) * ((1 - q a) / q a) := by
  rw [Spectral.coeffAt, Spectral.coeffAt, ← vacuum_coeff, ← vacuum_coeff,
    factor_poly e U cap n even z hz, zeroPairs, ← Spectral.count e U z hz 0,
    next_power z (circle e U cap z hz)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Spectral.count e U z hz]

theorem next_lower :
    (Spectral.coeffAt e (zeroPairs U) U).re * upperDeficit U z ≤
      (Spectral.coeffAt e (zeroPairs U + 2) U).re := by
  rw [next_exact e U cap n even z hz]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (coeff_leading e U cap n even).le
  intro a ha
  obtain ⟨h0, h1⟩ := upper_q z (circle e U cap z hz) ha
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ h0).mpr
    (mul_le_of_le_one_right (sub_nonneg.mpr h1.le) h1.le)) (by positivity)

omit hz in
theorem next_trace :
    (traceDeficit U - 2 * (zeroPairs U : ℝ)) * (Spectral.coeffAt e (zeroPairs U) U).re ≤
      4 * (Spectral.coeffAt e (zeroPairs U + 2) U).re := by
  obtain ⟨w, hw⟩ := resolve e U cap
  rw [trace_sum e U cap n even w hw, add_sub_cancel_left, mul_assoc, mul_comm (upperDeficit U w)]
  exact mul_le_mul_of_nonneg_left (next_lower e U cap n even w hw) (by norm_num)

end Actual

section Integration
open Gauge1655 Moment1655
variable {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Order N) (n : ℕ) (even : N.val = 2*n) (ha : 0 < a)
    (Z : ℂ[X]) (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)

include even ha vac

/-- Transfer a pointwise comparison using the original unnormalized Haar
laws. In particular this includes zero partition coefficients. -/
theorem integrate_step (k : ℕ) (A B : ℝ)
    (point : ∀ U : supportSet β b, A * (Spectral.coeffAt e k U.val).re ≤
      B * (Spectral.coeffAt e (k+2) U.val).re) :
    A * ‖Z.coeff k‖ ≤ B * ‖Z.coeff (k+2)‖ := by
  have m := spectral_vacuum a β b sym e n even ha Z vac
  rw [(m k).2.2, (m (k+2)).2.2, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono ((m k).1.const_mul A) ((m (k+2)).1.const_mul B)
  intro U
  dsimp only [weightedCoeff, spectralWeight]
  rw [mul_left_comm A, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (point U) (gauge_nonneg β b U.val)

/-- For h = 0 or 1, the only nonzero contribution at h comes from
the stratum with exactly h zero pairs. No parity conjecture is needed.
A trace estimate on that stratum alone suffices. -/
theorem integrated_next (h : ℕ) (small : h ≤ 1) (T : ℝ)
    (lower : ∀ U ∈ supportSet β b, zeroPairs U = h → T ≤ traceDeficit U) :
    (T - 2 * (h : ℝ)) * ‖Z.coeff h‖ ≤ 4 * ‖Z.coeff (h+2)‖ := by
  apply integrate_step a β b sym e n even ha Z vac
  intro U
  have cap := support_cap β b sym U.val U.property
  by_cases eq : zeroPairs U.val = h
  · have next := next_trace e U.val cap n even
    rw [eq] at next
    exact (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (lower U.val U.property eq) _)
      (coeff_nonnegative e U.val cap n even h).2).trans next
  · have vanish : Spectral.coeffAt e h U.val = 0 := by
      by_cases lt : h < zeroPairs U.val
      · exact coeff_below e U.val cap n even h lt
      · exact coeff_parity e U.val cap n even h (by omega)
    rw [vanish, Complex.zero_re, mul_zero]
    exact mul_nonneg (by norm_num) (coeff_nonnegative e U.val cap n even (h+2)).2

end Integration

section AllOrders
open scoped ComplexOrder

/-- The coefficientwise estimate also holds away from the first two
allowed powers. The derivative has the product rule, so the trace
contributions of independent polynomial factors add exactly. -/
def NonnegCoeffs (p : ℂ[X]) := ∀ k, 0 ≤ p.coeff k

theorem nc_add {p r : ℂ[X]} (hp : NonnegCoeffs p) (hr : NonnegCoeffs r) :
    NonnegCoeffs (p + r) := by
  intro k
  rw [coeff_add]
  exact add_nonneg (hp k) (hr k)

theorem nc_mul {p r : ℂ[X]} (hp : NonnegCoeffs p) (hr : NonnegCoeffs r) :
    NonnegCoeffs (p * r) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hp _) (hr _)

theorem nc_C {s : ℂ} (h : 0 ≤ s) : NonnegCoeffs (C s) := by
  intro j
  rw [coeff_C]
  split
  · exact h
  · exact le_rfl

theorem nc_X (k : ℕ) : NonnegCoeffs (X^k) := by
  intro j
  rw [coeff_X_pow]
  split
  · exact zero_le_one
  · exact le_rfl

def remainder (p : ℂ[X]) (t : ℝ) :=
  (1 + X^2) * (X * derivative p) - C (t : ℂ) * (X^2 * p)

def Growth (p : ℂ[X]) (t : ℝ) := NonnegCoeffs p ∧ NonnegCoeffs (remainder p t)

theorem growth_mul {p r : ℂ[X]} {t u : ℝ} (hp : Growth p t) (hr : Growth r u) :
    Growth (p * r) (t + u) := by
  have eq : remainder (p * r) (t + u) = remainder p t * r + p * remainder r u := by
    unfold remainder
    rw [derivative_mul, Complex.ofReal_add, map_add]
    ring
  refine ⟨nc_mul hp.1 hr.1, ?_⟩
  rw [eq]
  exact nc_add (nc_mul hp.2 hr.1) (nc_mul hp.1 hr.2)

theorem growth_one : Growth 1 0 := by
  refine ⟨by simpa using nc_X 0, ?_⟩
  intro j
  simp [remainder]

theorem growth_X : Growth X 1 := by
  have h : NonnegCoeffs X := by simpa using nc_X 1
  have eq : remainder X 1 = X := by
    simp [remainder]
    ring
  exact ⟨h, eq.symm ▸ h⟩

theorem growth_pow {p : ℂ[X]} {t : ℝ} (hp : Growth p t) (k : ℕ) :
    Growth (p^k) (k * t) := by
  induction k with
  | zero => simpa using growth_one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact growth_mul ih hp

theorem growth_product (s : Finset ℂ) (p : ℂ → ℂ[X]) (w : ℂ → ℝ)
    (hp : ∀ a ∈ s, Growth (p a) (w a)) :
    Growth (∏ a ∈ s, p a) (∑ a ∈ s, w a) := by
  induction s using Finset.induction_on with
  | empty => simpa using growth_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact growth_mul (hp a (Finset.mem_insert_self _ _))
      (ih fun b hb => hp b (Finset.mem_insert_of_mem hb))

theorem growth_factor (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 1) :
    Growth (C (s : ℂ) + C (1 - (s : ℂ)) * X^2) (2 * (1 - s)) := by
  have l : 0 ≤ (s : ℂ) := Complex.zero_le_real.mpr lo
  have h : 0 ≤ 1 - (s : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_le_real]
    exact sub_nonneg.mpr hi
  refine ⟨nc_add (nc_C l) (nc_mul (nc_C h) (nc_X 2)), ?_⟩
  have eq : remainder (C (s : ℂ) + C (1 - (s : ℂ)) * X^2) (2 * (1 - s)) =
      C (2 * (1 - (s : ℂ))) * X^2 * (C (1 - (s : ℂ)) + C (s : ℂ) * X^2) := by
    unfold remainder
    rw [map_add, derivative_C, derivative_C_mul, derivative_X_pow]
    norm_num
    ring
  rw [eq]
  exact nc_mul (nc_mul (nc_C (mul_nonneg (by norm_num) h)) (nc_X 2))
    (nc_add (nc_C h) (nc_mul (nc_C l) (nc_X 2)))

theorem euler_coeff (p : ℂ[X]) (k : ℕ) :
    (X * derivative p).coeff k = p.coeff k * (k : ℂ) := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

theorem growth_step {p : ℂ[X]} {t : ℝ} (hp : Growth p t) (k : ℕ) :
    (t - (k : ℝ)) * (p.coeff k).re ≤ ((k : ℝ) + 2) * (p.coeff (k+2)).re := by
  have h := (Complex.nonneg_iff.mp (hp.2 (k+2))).1
  rw [remainder, add_mul, one_mul, coeff_sub, coeff_add, coeff_C_mul,
    coeff_X_pow_mul, coeff_X_pow_mul, euler_coeff, euler_coeff] at h
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_im, Complex.natCast_re,
    mul_zero, zero_mul, sub_zero] at h
  push_cast at h
  linarith

end AllOrders

theorem growth_spectral {I : Type} [Fintype I] (z : I → ℂ)
    (hc : ∀ i, (z i).re = Complex.normSq (z i)) :
    Growth (spectralPoly z) (((Spectral.multiplicity z 0 / 2 : ℕ) : ℝ) +
      2 * ∑ a ∈ upper z, ((Spectral.multiplicity z a / 2 : ℕ) : ℝ) * (1 - q a)) := by
  rw [spectralPoly, Finset.mul_sum]
  apply growth_mul
  · simpa using growth_pow growth_X (Spectral.multiplicity z 0 / 2)
  apply growth_product
  intro a ha
  obtain ⟨l, h⟩ := upper_q z hc ha
  rw [mul_left_comm]
  exact growth_pow (growth_factor _ l.le h.le) _

/-- All formal mass degrees. No stratum or parity condition is imposed
and the right side involves the unshifted polynomial coefficients. -/
theorem trace_step {N : Side} (e : Order N) (U : Bkg N)
    (cap : PlaqBound matter U (1/60)) (n : ℕ) (even : N.val = 2*n) (k : ℕ) :
    (traceDeficit U - 2 * (k : ℝ)) * (Spectral.coeffAt e k U).re ≤
      2 * ((k : ℝ) + 2) * (Spectral.coeffAt e (k+2) U).re := by
  obtain ⟨z, hz⟩ := resolve e U cap
  have g := growth_spectral z (circle e U cap z hz)
  simp only [Spectral.count e U z hz] at g
  have h := growth_step g k
  rw [Spectral.coeffAt, Spectral.coeffAt, ← vacuum_coeff, ← vacuum_coeff,
    factor_poly e U cap n even z hz, trace_sum e U cap n even z hz,
    upperDeficit, zeroPairs]
  linarith only [h]

open Gauge1655 Moment1655

/-- A single uniform trace input gives a two-degree obstruction at
every order, including when a vacuum coefficient vanishes. -/
theorem integrated_trace {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Order N) (n : ℕ) (even : N.val = 2*n) (ha : 0 < a)
    (Z : ℂ[X]) (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
    (k : ℕ) (T : ℝ) (lower : ∀ U ∈ supportSet β b, T ≤ traceDeficit U) :
    (T - 2 * (k : ℝ)) * ‖Z.coeff k‖ ≤
      2 * ((k : ℝ) + 2) * ‖Z.coeff (k+2)‖ := by
  apply integrate_step a β b sym e n even ha Z vac
  intro U
  have cap := support_cap β b sym U.val U.property
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right (lower U.val U.property) _)
    (coeff_nonnegative e U.val cap n even k).2).trans
      (trace_step e U.val cap n even k)

#print axioms first_mul
#print axioms first_pow
#print axioms first_product
#print axioms first_linear
#print axioms shift_even
#print axioms next_power
#print axioms trace_by_fiber
#print axioms trace_modes
#print axioms trace_sum
#print axioms next_exact
#print axioms next_lower
#print axioms next_trace
#print axioms integrate_step
#print axioms integrated_next
#print axioms nc_add
#print axioms nc_mul
#print axioms nc_C
#print axioms nc_X
#print axioms growth_mul
#print axioms growth_one
#print axioms growth_X
#print axioms growth_pow
#print axioms growth_product
#print axioms growth_factor
#print axioms euler_coeff
#print axioms growth_step
#print axioms growth_spectral
#print axioms trace_step
#print axioms integrated_trace

end Higher1655
