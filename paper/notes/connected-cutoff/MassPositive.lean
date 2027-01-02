import MassIrreducible
import MassDegree
import MassPolynomial

/-! # Positivity of every mass coefficient, including at exact zero modes -/
namespace Paper.Occupied
open Polynomial
noncomputable section

private theorem normalized_coeff_nonneg (P : Polynomial ℝ) (h1 : P.eval 1 = 1)
    (h : ∀ q : Polynomial ℝ, Irreducible q → q ∣ P → q.eval 1 = 1 →
      ∀ j, 0 ≤ q.coeff j) : ∀ j, 0 ≤ P.coeff j := by
  by_cases he : P.natDegree = 0
  · have hp := eq_C_of_natDegree_eq_zero he
    rw [hp,eval_C] at h1
    intro j
    rw [hp,coeff_C,h1]
    exact ite_nonneg zero_le_one le_rfl
  have hp : P ≠ 0 := by
    intro e
    simp [e] at h1
  obtain ⟨q,hq,r,hr⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu : IsUnit P => he (natDegree_eq_zero_of_isUnit hu)) hp
  have hv : q.eval 1 * r.eval 1 = 1 := by rwa [hr,eval_mul] at h1
  have hn : q.eval 1 ≠ 0 := left_ne_zero_of_mul (ne_zero_of_eq_one hv)
  let s := q * C (q.eval 1)⁻¹
  let t := C (q.eval 1) * r
  have hst : P = s*t := by
    unfold s t
    rw [mul_assoc,← mul_assoc (C _),← map_mul,inv_mul_cancel₀ hn,map_one,one_mul,hr]
  have hs : Irreducible s :=
    (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)))).mpr hq
  have hs1 : s.eval 1 = 1 := by
    unfold s
    rw [eval_mul,eval_C,mul_inv_cancel₀ hn]
  have ht1 : t.eval 1 = 1 := by
    unfold t
    rw [eval_mul,eval_C,hv]
  have hlt : t.natDegree < P.natDegree := by
    have ht : t ≠ 0 := by
      intro e
      simp [e] at ht1
    rw [hst,natDegree_mul hs.ne_zero ht]
    exact Nat.lt_add_of_pos_left (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hs))
  have hs' := h s hs ⟨t,hst⟩ hs1
  have ht' := normalized_coeff_nonneg t ht1 fun p hi hd =>
    h p hi (hd.trans (by rw [hst]; exact dvd_mul_left t s : t ∣ P))
  intro j
  rw [hst,coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hs' _) (ht' _)
termination_by P.natDegree

theorem mass_coeff_nonneg {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    {P : Polynomial ℝ} (hp : P.eval 1 = 1)
    (he : ∀ m : ℝ, P.eval m = (gluinoIntegral cut U m 0).re) :
    ∀ j, 0 ≤ P.coeff j := by
  obtain ⟨d,h0,h1,e⟩ := mass_polynomial_spectrum cut U h he
  apply normalized_coeff_nonneg P hp
  intro q hq hd hq1
  have hf := dvd_pow hd (show 4 ≠ 0 by decide)
  rw [e] at hf
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hf
  exact mass_factor (h0 i) (h1 i) hq hi hq1

end
end Paper.Occupied
