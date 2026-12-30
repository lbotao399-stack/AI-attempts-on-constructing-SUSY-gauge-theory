import SectorGap.AxisRates

/-!
# The remaining chiral and time components

Use the scalar–scalar chiral identity, the involutive mirror and the
central rotation. The only measured mixed limit here is the one with
the chiral field on the left.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open scoped ComplexConjugate
open Point LatticeDag.Xi LatticeDag.Charges

variable {T : Theory} {K : Ker T.L}

structure Mirror (T : Theory) (K : Ker T.L) : Prop where
  pair : ∀ d, 0 < d → ∀ V W, conj (entry K d V W) = entry K d (T.star W) (T.star V)
  scalar : ∃ c : ℂ, c ≠ 0 ∧ T.star T.φ = c • T.φb
  time : T.star (T.R 0) = T.R 0

theorem Mirror.constant (m : Mirror T K) {ξ : ℂ}
    (p : ∀ d, 0 < d → entry K d T.φ T.φ = ξ) :
    ∀ d, 0 < d → ∀ t, 0 < t → entry K d T.φb T.φb = entry K t T.φb T.φb := by
  obtain ⟨c,nz,h⟩ := m.scalar
  have q (d) (hd : 0 < d) : conj ξ = c * (c * entry K d T.φb T.φb) := by
    rw [← p d hd,m.pair d hd,h,smul_left,smul_right]
  intro d hd t ht
  exact mul_left_cancel₀ nz (mul_left_cancel₀ nz ((q d hd).symm.trans (q t ht)))

theorem Mirror.cross (m : Mirror T K)
    (t : Rate K 0 2 T.φ (T.R 0) 0) : Rate K 2 1 (T.R 0) T.φb 0 := by
  obtain ⟨c,nz,h⟩ := m.scalar
  have q : Tendsto (fun d => conj (weight d 0 2 * entry K d T.φ (T.R 0)) / c)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,map_zero,zero_div] using
      (((Complex.continuous_conj.tendsto 0).comp t).div_const c)
  refine q.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [map_mul,weight_real,m.pair d hd,h,m.time,smul_right]
  have w : weight d 0 2 = weight d 2 1 := by
    rw [weight,weight, mul_right_comm]
    rfl
  rw [w,mul_left_comm,mul_div_cancel_left₀ _ nz]

theorem scalar_pair (cl : Clauses T K) (c : ChiralLabelsT T) {d : ℝ} (hd : 0 < d) :
    entry K d T.φ T.φb = entry K d T.φb T.φ := by
  have q := exchange cl hd (V := T.φb) (c.φ_scalar _).2 T.φ
  rwa [(c.φ_scalar _).1,(c.φ_scalar _).2] at q

theorem time_pair (cl : Clauses T K) (c : ChiralLabelsT T) {V : T.L}
    (v : ∀ g, T.rot g V = V) {d : ℝ} (hd : 0 < d) :
    entry K d (T.R 0) V = -entry K d V (T.R 0) := by
  have q := exchange cl hd (V := V) (v _) (T.R 0)
  rw [antipode c, v,neg_left] at q
  exact neg_eq_iff_eq_neg.mp q

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.Mirror.constant
#print axioms SectorGap.AxisTest.Mirror.cross
#print axioms SectorGap.AxisTest.scalar_pair
#print axioms SectorGap.AxisTest.time_pair
