import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Finite incidence and exponential comparison reductions for the actual dense
coarse rough marginal. The source-pinned local compactness/branch continuity
gap and actual physical Pfaffian coefficient norm are written analytic
inputs, not assumed consequences of this file. No fixed-V conditional mixing
theorem is stated.
-/
namespace DenseRoughMarginal
open scoped BigOperators
open Finset

section Incidence
variable {ι α : Type*} [Fintype α] [DecidableEq α]

/-- Each local energy is a sum over its full reads. Charge each original
energy by the bounded number of local sets which read it. -/
theorem sum_local_energy_le (D : Finset ι) (reads : ι → Finset α)
    (E : α → ℝ) (M : ℝ) (hE : ∀ a, 0 ≤ E a)
    (hM : ∀ a : α, (∑ i ∈ D, if a ∈ reads i then (1:ℝ) else 0) ≤ M) :
    ∑ i ∈ D, ∑ a ∈ reads i, E a ≤ M * ∑ a : α, E a := by
  classical
  calc
    (∑ i ∈ D, ∑ a ∈ reads i, E a) =
        ∑ i ∈ D, ∑ a : α, if a ∈ reads i then E a else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp
    _ = ∑ a : α, ∑ i ∈ D, if a ∈ reads i then E a else 0 :=
      Finset.sum_comm
    _ = ∑ a : α, (∑ i ∈ D, if a ∈ reads i then (1:ℝ) else 0) * E a := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      split <;> simp_all
    _ ≤ ∑ a : α, M * E a := by
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hM a) (hE a)
    _ = M * ∑ a : α, E a := by rw [Finset.mul_sum]

/-- Finite incidence reduction from a per-deep-face local gap to the
total joint Wilson/noise energy. The real source provides both the local
gap and the physical multiplicity bound. -/
theorem dense_global_energy (D : Finset ι) (reads : ι → Finset α)
    (E : α → ℝ) (M c0 : ℝ) (hE : ∀ a, 0 ≤ E a)
    (hMpos : 0 < M)
    (hM : ∀ a : α, (∑ i ∈ D, if a ∈ reads i then (1:ℝ) else 0) ≤ M)
    (hgap : ∀ i ∈ D, c0 ≤ ∑ a ∈ reads i, E a) :
    c0/M * (D.card : ℝ) ≤ ∑ a : α, E a := by
  have hlo : c0 * (D.card : ℝ) ≤ ∑ i ∈ D, ∑ a ∈ reads i, E a := by
    calc
      _ = ∑ _i ∈ D, c0 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hgap
  have hhi := sum_local_energy_le D reads E M hE hM
  rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
  exact hlo.trans (by simpa [mul_comm] using hhi)

/-- A density lower bound on number of deep flags/faces gives an
extensive Boltzmann suppression (nonnegative beta is essential). -/
theorem extensive_boltzmann (β c δ N k H : ℝ)
    (hβ : 0 ≤ β) (hc : 0 ≤ c) (hd : δ*N ≤ k)
    (hH : c*k ≤ H) :
    Real.exp (-β*H) ≤ Real.exp (-β*c*δ*N) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hd hc
  have hg := mul_le_mul_of_nonneg_left (h.trans hH) hβ
  nlinarith
end Incidence

section Comparisons
/-- A bound on the actual quotient from two exponentiated estimates with
the same positive prefactor. No estimate of a fixed rough-sector
conditional denominator is inferred from this lemma. -/
theorem normalized_exp_comparison (num den A x y : ℝ)
    (hA : 0 < A) (hn : num ≤ A * Real.exp x)
    (hd : A * Real.exp y ≤ den) :
    num / den ≤ Real.exp (x-y) := by
  have hp : 0 < den := lt_of_lt_of_le (mul_pos hA (Real.exp_pos y)) hd
  rw [div_le_iff₀ hp]
  calc
    num ≤ A * Real.exp x := hn
    _ = Real.exp (x-y) * (A * Real.exp y) := by
      rw [mul_comm (Real.exp (x-y)), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (x-y) * den := mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le

/-- All true normalized comparison costs are retained. The source
cost may be zero for the scalar marginal, or the actual full coefficient
norm majorant for an integrated source-weighted numerator. -/
theorem dense_marginal_comparison (num den A N β c δ Cdet CH Csrc : ℝ)
    (hA : 0 < A)
    (hn : num ≤ A * Real.exp (N*(-β*c*δ + Csrc)))
    (hd : A * Real.exp (N*(-β*c*δ/2 - Cdet - CH)) ≤ den) :
    num / den ≤ Real.exp (N*(-β*c*δ/2 + Cdet + CH + Csrc)) := by
  have hh := normalized_exp_comparison num den A _ _ hA hn hd
  convert hh using 2; ring

/-- Scalar global coarse probability is the zero-source specialization. -/
theorem dense_scalar_probability (num den A N β c δ Cdet CH : ℝ)
    (hA : 0 < A)
    (hn : num ≤ A * Real.exp (N*(-β*c*δ)))
    (hd : A * Real.exp (N*(-β*c*δ/2 - Cdet - CH)) ≤ den) :
    num / den ≤ Real.exp (N*(-β*c*δ/2 + Cdet + CH)) := by
  have h := dense_marginal_comparison num den A N β c δ Cdet CH 0 hA
    (by simpa using hn) hd
  simpa using h

/-- Positive gap and fixed finite source/radius costs overcome an
extensive majorant at a sufficiently large fixed-stage beta. -/
theorem dense_exponential_rate (N β c δ C q : ℝ)
    (hN : 0 ≤ N) (h : C + q ≤ β*c*δ/2) :
    Real.exp (N*(-β*c*δ/2+C)) ≤ Real.exp (-N*q) := by
  apply Real.exp_le_exp.mpr
  have hl : -β*c*δ/2+C ≤ -q := by linarith
  simpa [mul_neg] using mul_le_mul_of_nonneg_left hl hN
end Comparisons

section QuantitativeGap
/-- Four actual oriented bond mismatch distances are charged by their
four price squares, not separately duplicated. -/
theorem four_mismatch_square (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

/-- Squaring the actual nonnegative threshold estimate. -/
theorem threshold_square (τ K t H : ℝ)
    (hτ : 0 ≤ τ) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hq : τ ≤ K*t) (hH : t^2 = 2*H) :
    τ^2 ≤ 2*K^2*H := by
  have h : τ^2 ≤ (K*t)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (add_nonneg (mul_nonneg hK ht) hτ)]
  calc
    τ^2 ≤ (K*t)^2 := h
    _ = K^2*t^2 := by ring
    _ = 2*K^2*H := by rw [hH]; ring

/-- The quantitative local gap reduction: either the lex-tree gauge
error exceeds its admitted branch cutoff, or the four actual predictor
mismatches yield the lower target-chord energy. The path/branch estimates
which instantiate hScale and hNear remain source-pinned analytic proofs. -/
theorem quadratic_threshold_gap (Ef En a aStar R K τ : ℝ)
    (_hEf : 0 ≤ Ef) (hEn : 0 ≤ En)
    (hR : 0 < R) (hK : 0 < K) (hStar : 0 ≤ aStar)
    (hτ : 0 ≤ τ)
    (hScale : a^2 = 72*R^2*Ef)
    (hNear : a ≤ aStar → ∃ t : ℝ, 0 ≤ t ∧ t^2 = 2*(Ef+En) ∧ τ ≤ K*t) :
    min (aStar^2/(72*R^2)) (τ^2/(2*K^2)) ≤ Ef+En := by
  by_cases ha : a ≤ aStar
  · obtain ⟨t, ht, ht2, hτt⟩ := hNear ha
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity : 0 < 2*K^2)).2
    have h := threshold_square τ K t (Ef+En) hτ hK.le ht hτt ht2
    nlinarith
  · have hpos : aStar < a := lt_of_not_ge ha
    have h : aStar^2 ≤ a^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hpos.le)
        (add_nonneg (hStar.trans hpos.le) hStar)]
    apply (min_le_left _ _).trans
    apply (div_le_iff₀ (by positivity : 0 < 72*R^2)).2
    rw [hScale] at h
    have hh := mul_nonneg (show 0 ≤ 72*R^2 by positivity) hEn
    nlinarith

/-- The selected joint fine/coarse Haar ball radius pays the threshold
energy denominator with factor one half, at the same physical law. -/
theorem lower_neighborhood_energy (N H A ε c δ : ℝ)
    (hN : 0 ≤ N) (hA : 0 < A)
    (hε : ε^2 ≤ c*δ/(2*A))
    (hH : H ≤ N*A*ε^2) :
    H ≤ N*c*δ/2 := by
  have h := (le_div_iff₀ (by positivity : 0 < 2*A)).1 hε
  have hh : A*ε^2 ≤ c*δ/2 := by nlinarith
  exact hH.trans (by nlinarith [mul_le_mul_of_nonneg_left hh hN])

/-- Once the explicit quadratic threshold branch is selected, the
remaining globalization costs are overcome by the stated reserve. -/
theorem moving_threshold_rate (N β τ δ M K C : ℝ)
    (hN : 0 ≤ N) (hM : 0 < M) (hK : 0 < K)
    (hC : C ≤ β*τ^2*δ/(8*M*K^2)) :
    Real.exp (N*(-β*(τ^2/(2*M*K^2))*δ/2+C))
      ≤ Real.exp (-N*β*τ^2*δ/(8*M*K^2)) := by
  apply Real.exp_le_exp.mpr
  have he : -β*(τ^2/(2*M*K^2))*δ/2 + C
       ≤ -β*τ^2*δ/(8*M*K^2) := by
    calc
      _ ≤ -β*(τ^2/(2*M*K^2))*δ/2 + β*τ^2*δ/(8*M*K^2) :=
        add_le_add_right hC _
      _ = _ := by field_simp; ring
  calc
    _ ≤ N*(-β*τ^2*δ/(8*M*K^2)) := mul_le_mul_of_nonneg_left he hN
    _ = _ := by ring

/-- The actual monitor's fixed-geometry exp(2(loglog x)^2) lower rate,
divided by log x = exp(loglog x), dominates exp((loglog x)^2) for loglog x≥1. -/
theorem monitor_log_ratio (y : ℝ) (hy : 1 ≤ y) :
    Real.exp (y^2) ≤ Real.exp (2*y^2)/Real.exp y := by
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ y-1 by linarith)]
end QuantitativeGap

#print axioms sum_local_energy_le
#print axioms dense_global_energy
#print axioms extensive_boltzmann
#print axioms normalized_exp_comparison
#print axioms dense_marginal_comparison
#print axioms dense_scalar_probability
#print axioms dense_exponential_rate
#print axioms four_mismatch_square
#print axioms threshold_square
#print axioms quadratic_threshold_gap
#print axioms lower_neighborhood_energy
#print axioms moving_threshold_rate
#print axioms monitor_log_ratio
end DenseRoughMarginal
