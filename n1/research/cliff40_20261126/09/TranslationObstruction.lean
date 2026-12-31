import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Rat
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/- Formal algebraic core: strict loss in the raw path mean; trace distinguishes
   finite matrix determinant pencils on every infinite set of masses.
   The source-pinned lattice geometry, Wilson form and actual normalized law
   are supplied in the accompanying mathematical proof. -/
namespace Cliff40
open scoped BigOperators
open Matrix

theorem path_mean_square (a b p : ℝ) :
    ((1-p)*a+p*b)^2 = (1-p)*a^2+p*b^2-p*(1-p)*(a-b)^2 := by ring

def sqSum {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ := ∑ i, (a i)^2

theorem path_mean_deficit {ι : Type*} [Fintype ι] (a b : ι → ℝ) (p : ℝ) :
    sqSum (fun i => (1-p)*a i+p*b i) =
      (1-p)*sqSum a+p*sqSum b-p*(1-p)*sqSum (fun i => a i-b i) := by
  unfold sqSum
  simp_rw [path_mean_square, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem path_mean_strict {ι : Type*} [Fintype ι] (a b : ι → ℝ) (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (heq : sqSum a = sqSum b)
    (hne : a ≠ b) :
    sqSum (fun i => (1-p)*a i+p*b i) < sqSum a := by
  classical
  have hx : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hx
  have hpos : 0 < sqSum (fun i => a i-b i) := by
    unfold sqSum
    have hi' : 0 < (a i-b i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
    exact hi'.trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (a j-b j)) (Finset.mem_univ i))
  rw [path_mean_deficit, ← heq]
  have hmul : 0 < p*(1-p)*sqSum (fun i => a i-b i) :=
    mul_pos (mul_pos hp (sub_pos.mpr hp1)) hpos
  nlinarith

theorem trace_gram_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (Q : Matrix ι κ ℝ) :
    trace (Q.transpose * Q) = ∑ i, ∑ j, (Q i j)^2 := by
  simp only [trace, diag_apply, pow_two]
  exact Finset.sum_comm

theorem pencil_ne_charpoly {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (A B : Matrix ι ι K) (htrace : trace A ≠ trace B) :
    (-A).charpoly ≠ (-B).charpoly := by
  intro h
  apply htrace
  have ha := trace_eq_neg_charpoly_nextCoeff (-A)
  have hb := trace_eq_neg_charpoly_nextCoeff (-B)
  rw [h] at ha
  rw [trace_neg] at ha hb
  exact neg_injective (ha.trans hb.symm)

theorem pencil_finite_coincidence {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (A B : Matrix ι ι K) (htrace : trace A ≠ trace B) :
    Set.Finite {m : K | det (scalar ι m + A) = det (scalar ι m + B)} := by
  by_contra! hinf
  have h : Set.Infinite {m : K | (-A).charpoly.eval m = (-B).charpoly.eval m} := by
    simpa only [eval_charpoly, sub_neg_eq_add] using hinf
  exact pencil_ne_charpoly A B htrace (Polynomial.eq_of_infinite_eval_eq _ _ h)

theorem pencil_witness {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (A B : Matrix ι ι K) (htrace : trace A ≠ trace B)
    (S : Set K) (hS : S.Infinite) :
    ∃ m ∈ S, det (scalar ι m + A) ≠ det (scalar ι m + B) := by
  by_contra! h
  exact hS ((pencil_finite_coincidence A B htrace).subset h)

-- If both positive kernel factors have the prescribed pointwise identity,
-- a common normalizer cannot repair lack of scalar invariance.
theorem normalized_law_obstruction (K₁ K₂ ρ f₁ f₂ R Z Z' : ℝ)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hρ : 0 < ρ) (hZ : 0 < Z) (_hZ' : 0 < Z')
    (hne : f₁ ≠ f₂) :
    ¬ (K₁ * ρ * f₁ / Z = K₁ * R / Z' ∧ K₂ * ρ * f₂ / Z = K₂ * R / Z') := by
  rintro ⟨h₁,h₂⟩
  have h₁' : ρ * f₁ / Z = R / Z' := by
    apply mul_left_cancel₀ (ne_of_gt hK₁)
    simpa [mul_div_assoc, mul_assoc] using h₁
  have h₂' : ρ * f₂ / Z = R / Z' := by
    apply mul_left_cancel₀ (ne_of_gt hK₂)
    simpa [mul_div_assoc, mul_assoc] using h₂
  apply hne
  have he := h₁'.trans h₂'.symm
  have he' : ρ * f₁ = ρ * f₂ := (div_left_inj₀ (ne_of_gt hZ)).mp he
  exact mul_left_cancel₀ (ne_of_gt hρ) he'

-- Exact rational witness after taking the real part of the scaled
-- Gaussian-integer determinant polynomial.
theorem rational_denominator_excludes (P : Polynomial ℤ) (q : ℕ)
    (hq : 0 < q) (hP : P ≠ 0) (hb : P.leadingCoeff.natAbs < q) :
    Polynomial.aeval ((q : ℚ)⁻¹) P ≠ 0 := by
  intro h
  have hd := den_dvd_of_is_root h
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Rat.isFractionRingDen, Rat.inv_natCast_den_of_pos hq] at hd'
  have hp : 0 < P.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  exact (not_le_of_gt hb) (Nat.le_of_dvd hp hd')

-- The same-law obstruction is a measure-theoretic one, not merely a
-- pointwise statement that could disappear on a null set.
open MeasureTheory Filter in
theorem normalized_law_ae_obstruction {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (μ : Measure Ω) [μ.IsOpenPosMeasure] (T : Ω → Ω)
    (K F R : Ω → ℝ) (Z Z' : ℝ)
    (hT : QuasiMeasurePreserving T μ μ) (hTc : Continuous T) (hFc : Continuous F)
    (hK : ∀ x, 0 < K x) (hZ : 0 < Z) (hR : ∀ x, R (T x) = R x)
    (x₀ : Ω) (hne : F (T x₀) ≠ F x₀) :
    ¬ ((fun x => K x * F x / Z) =ᵐ[μ] (fun x => K x * R x / Z')) := by
  intro he
  have hs : ∀ᵐ x ∂μ, F x / Z = R x / Z' := he.mono fun x hx => by
    apply mul_left_cancel₀ (ne_of_gt (hK x))
    simpa [mul_div_assoc] using hx
  have htS := hT.ae hs
  have hinv : (fun x => F (T x)) =ᵐ[μ] F := by
    filter_upwards [hs, htS] with x hx ht
    rw [hR x] at ht
    exact (div_left_inj₀ (ne_of_gt hZ)).mp (ht.trans hx.symm)
  have heq := Measure.eq_of_ae_eq hinv (hFc.comp hTc) hFc
  exact hne (congr_fun heq x₀)

#print axioms path_mean_square
#print axioms path_mean_deficit
#print axioms path_mean_strict
#print axioms trace_gram_sq
#print axioms pencil_ne_charpoly
#print axioms pencil_finite_coincidence
#print axioms pencil_witness
#print axioms normalized_law_obstruction
#print axioms rational_denominator_excludes
#print axioms normalized_law_ae_obstruction
end Cliff40
