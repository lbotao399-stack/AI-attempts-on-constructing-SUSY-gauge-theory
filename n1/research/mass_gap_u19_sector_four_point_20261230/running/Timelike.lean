import SectorRunning.Circle

/-! An imaginary angle turns a timelike frequency into a real positive Laplace frequency. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
variable {r : ℝ}

theorem boost {E p : ℝ} (hp : 0 ≤ p) (he : p < E) :
    ∃ m a : ℝ, 0 < m ∧ m ≤ E ∧ m * Real.cosh a = E ∧ m * Real.sinh a = p := by
  let m := Real.sqrt (E^2 - p^2)
  let a := Real.arsinh (p / m)
  have hE := hp.trans he.le
  have hd : 0 < E^2 - p^2 := sub_pos.mpr (pow_lt_pow_left₀ he hp (by decide))
  have hm : 0 < m := Real.sqrt_pos.mpr hd
  have hsq : m^2 = E^2 - p^2 := Real.sq_sqrt hd.le
  have hs : m * Real.sinh a = p := by
    unfold a
    rw [Real.sinh_arsinh]
    field_simp
  have hc : m * Real.cosh a = E := by
    apply (sq_eq_sq₀ (mul_pos hm (Real.cosh_pos _)).le hE).mp
    have h := congrArg (fun t : ℝ => m^2 * t) (Real.cosh_sq_sub_sinh_sq a)
    calc
      _ = m^2 + (m * Real.sinh a)^2 := by
        simp only [mul_pow]
        linear_combination h
      _ = E^2 := by rw [hs,hsq]; ring
  refine ⟨m,a,hm,?_,hc,hs⟩
  nlinarith [sq_nonneg p]

theorem Disk.timelike (b : Disk r) {E p : ℝ} (hp : 0 ≤ p) (he : p < E) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ E ∧ transform b.μ E (p * I) = transform b.μ m 0 := by
  obtain ⟨m,a,hm,hl,hc,hs⟩ := boost hp he
  refine ⟨m,hm.le,hl,?_⟩
  have eq := b.rotate m (a * I)
  rwa [cos_mul_I,sin_mul_I,← ofReal_cosh,← ofReal_sinh,← mul_assoc (m:ℂ),
    ← ofReal_mul,← ofReal_mul,hc,hs] at eq

#print axioms SectorRunning.boost
#print axioms SectorRunning.Disk.timelike

end SectorRunning
end
