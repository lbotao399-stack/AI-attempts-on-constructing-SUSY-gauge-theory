import AxialPhase
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Exact discrete Fourier projection onto zero lattice index

The possible frequencies come from the coefficient support at unit
mass. No strengthened divisibility assumption on the index is used.
-/
set_option maxHeartbeats 700000
namespace Paper.Occupied
open Complex Polynomial
noncomputable section

theorem axial_frequency {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (hu : Regular U) :
    ∃ k : ℤ, k.natAbs ≤ 6*N.val^4 ∧ latticeIndex cut U = 2*(k:ℂ) := by
  have h1 : (massPoly cut U).eval 1 = 1 := (mass_polynomial cut U).choose_spec.1
  have hn : ∃ j, (massPoly cut U).coeff j ≠ 0 := by
    by_contra! h
    rw [eval_eq_sum_range] at h1
    simp [h] at h1
  obtain ⟨j,hj⟩ := hn
  obtain ⟨l,hl,he⟩ := axial_mass_support cut U hu j hj
  have hd := (Polynomial.le_natDegree_of_ne_zero hj).trans
    (mass_degree cut U hu (massPoly_eval cut U))
  refine ⟨(j:ℤ)-2*l,by omega,?_⟩
  push_cast
  exact he

theorem axial_fourier {L : ℕ} (hl : 0 < L) (ν : ℂ)
    (hk : ∃ k : ℤ, k.natAbs < L ∧ ν = 2*(k:ℂ)) :
    (∑ n ∈ Finset.range L, Complex.exp (I * ↑(2*Real.pi*n/L:ℝ) * ν / 2)) =
      if ν = 0 then (L:ℂ) else 0 := by
  by_cases hν : ν = 0
  · simp [hν]
  rw [if_neg hν]
  obtain ⟨k,hk,rfl⟩ := hk
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  let w : ℂ := (k:ℂ)*(2*Real.pi*I)/L
  have hne : Complex.exp w ≠ 1 := by
    intro h
    obtain ⟨t,ht⟩ := Complex.exp_eq_one_iff.mp h
    have hpi : (2*Real.pi*I:ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have he : k = t*(L:ℤ) := by
      have he' : (k:ℂ) = (t:ℂ)*L := by
        apply mul_right_cancel₀ hpi
        rw [mul_right_comm (t:ℂ)]
        exact (div_eq_iff hL).mp ht
      exact_mod_cast he'
    have ht' : t ≠ 0 := by
      intro e
      apply hν
      simp [he,e]
    rw [he,Int.natAbs_mul,Int.natAbs_natCast] at hk
    exact (not_le.mpr hk) (Nat.le_mul_of_pos_left L (Int.natAbs_pos.mpr ht'))
  have hpow : Complex.exp w ^ L = 1 := by
    rw [← Complex.exp_nat_mul,show (L:ℂ)*w = k*(2*Real.pi*I) by
      unfold w; field_simp,Complex.exp_int_mul_two_pi_mul_I]
  have hh (n : ℕ) : Complex.exp (I * ↑(2*Real.pi*n/L:ℝ) * (2*(k:ℂ)) / 2) =
      Complex.exp w ^ n := by
    rw [← Complex.exp_nat_mul]
    congr 1
    unfold w
    push_cast
    ring
  simp_rw [hh]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [geom_sum_mul,hpow,sub_self,zero_mul]

theorem axialMass_projector {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
    (hu : Regular U) (m : ℝ) {L : ℕ} (hl : 6*N.val^4 < L) :
    (∑ n ∈ Finset.range L, axialMass cut U m (2*Real.pi*n/L)) =
      if latticeIndex cut U = 0 then (L:ℂ) * Complex.ofReal ((massPoly cut U).eval m) else 0 := by
  obtain ⟨k,hk,he⟩ := axial_frequency cut U hu
  simp_rw [axialMass_eq cut U hu]
  rw [← Finset.sum_mul,axial_fourier (by omega) _ ⟨k,hk.trans_lt hl,he⟩,ite_mul,zero_mul]

end
end Paper.Occupied
