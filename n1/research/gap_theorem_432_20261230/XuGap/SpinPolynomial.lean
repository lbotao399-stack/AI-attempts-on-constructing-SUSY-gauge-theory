import Mathlib

/-!
# Independent polarizations from any open part of the real null sphere

In a stereographic chart use the pure spinors (1,z) and (1,conj z).
Along a real line the contraction is a single polynomial. Complexify
that line to recover independent undotted and dotted coordinates.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

open Polynomial

open scoped ComplexConjugate

variable {m n : ℕ}

def spinPolynomial (c : Fin m → Fin n → ℂ) (z w : ℂ) : ℂ :=
  ∑ i, ∑ j, c i j * z^i.val * w^j.val

theorem spin_line {c : Fin m → Fin n → ℂ} (a b : ℂ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, spinPolynomial c (a + t*b) (conj (a + t*b)) = 0)
    (t : ℂ) : spinPolynomial c (a+t*b) (conj a + t*conj b) = 0 := by
  let p : ℂ[X] := ∑ i, ∑ j, C (c i j) * (C a + X * C b)^i.val *
    (C (conj a) + X * C (conj b))^j.val
  have he (z : ℂ) : eval z p = spinPolynomial c (a+z*b) (conj a + z*conj b) := by
    simp only [p,spinPolynomial,eval_finsetSum,eval_mul,eval_pow,eval_add,eval_C,eval_X]
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine ((infinite_of_mem_nhds (0:ℝ) h).image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨r,hr,rfl⟩
    change eval (r:ℂ) p = 0
    rw [he]
    change spinPolynomial c _ _ = 0 at hr
    simpa only [map_add,map_mul,Complex.conj_ofReal] using hr
  rw [← he,hz,Polynomial.eval_zero]

theorem spin_independent {c : Fin m → Fin n → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hu : U.Nonempty) (h : ∀ z ∈ U, spinPolynomial c z (conj z) = 0)
    (z w : ℂ) : spinPolynomial c z w = 0 := by
  obtain ⟨a,ha⟩ := hu
  have h' (x : ℂ) : spinPolynomial c x (conj x) = 0 := by
    have hc : Continuous (fun r : ℝ => a + r * (x-a)) := by fun_prop
    have hh : ∀ᶠ t : ℝ in 𝓝 0, spinPolynomial c (a+t*(x-a)) (conj (a+t*(x-a))) = 0 := by
      have hi : (fun r : ℝ => a + r * (x-a)) 0 ∈ U := by simpa using ha
      filter_upwards [hc.continuousAt (ho.mem_nhds hi)] with r hr
      exact h _ hr
    simpa using spin_line a (x-a) hh 1
  let p := (z+conj w)/2
  let q := (z-conj w)/(2*Complex.I)
  have hx := spin_line (c := c) p q (Eventually.of_forall fun _ => h' _) Complex.I
  have e : p + Complex.I*q = z := by
    unfold p q
    field_simp
    ring
  have f : conj p + Complex.I*conj q = w := by
    unfold p q
    simp only [map_div₀,map_add,map_sub,map_mul,map_ofNat,starRingEnd_self_apply,Complex.conj_I]
    field_simp
    ring
  rwa [e,f] at hx

theorem polynomial_coefficients {a : Fin m → ℂ}
    (h : ∀ z : ℂ, (∑ i, a i * z^i.val) = 0) (j : Fin m) : a j = 0 := by
  let p : ℂ[X] := ∑ i, C (a i) * X^i.val
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_univ.mono fun z _ => ?_
    change eval z p = 0
    simpa only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using h z
  have h' := congrArg (fun f : ℂ[X] => f.coeff j.val) hz
  simpa [p,Polynomial.finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using h'

theorem spin_coefficients {c : Fin m → Fin n → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hu : U.Nonempty) (h : ∀ z ∈ U, spinPolynomial c z (conj z) = 0)
    (i : Fin m) (j : Fin n) : c i j = 0 := by
  apply polynomial_coefficients (a := c i) _ j
  intro w
  apply polynomial_coefficients (a := fun l => ∑ k, c l k * w^k.val) _ i
  intro z
  simp_rw [Finset.sum_mul,mul_right_comm _ (w^_)]
  exact spin_independent ho hu h z w

end XuGap
