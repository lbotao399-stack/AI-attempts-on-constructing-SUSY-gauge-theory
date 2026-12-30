import XuGap.WardGramWeight

/-!
# The zero-threshold comparison is precisely the original vacuum
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
variable {p : ℕ}

theorem zero_power (hp : 0 < p) :
    pressure A p 0 ^ (4*p) = ‖A.det‖ ^ (2*p) := by
  rw [pressure,Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity),
    smooth,zero_pow (by positivity : 2*p ≠ 0),Complex.ofReal_zero,zero_smul,add_zero,
    Matrix.det_pow, Matrix.det_mul,Matrix.det_conjTranspose,norm_pow,norm_mul,norm_star,
    pow_mul, sq]

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)
attribute [local instance] slot_nonzero

theorem zero_pressure (ha : gaugeDensity β U ≠ 0) (hp : 0 < p) :
    pressure (kernel U m) p 0 = ‖vacuum U m‖ := by
  have he : vacuum U m ^ 2 = (kernel U m).det :=
    pfaffian_square _ (slot_even _) (skew_majorana β U m ha)
  have h := zero_power (kernel U m) hp
  rw [← he,norm_pow,← pow_mul,show 2*(2*p) = 4*p by omega] at h
  exact le_antisymm (le_of_pow_le_pow_left₀ (by positivity) (norm_nonneg _) h.le)
    (le_of_pow_le_pow_left₀ (by positivity) (pressure_nonneg _ _ _) h.ge)

theorem zero_cast (e : Even n) (hm : 0 ≤ m) (hp : 0 < p) :
    (density β m p 0 U:ℂ) = (gaugeDensity β U:ℂ) * vacuum U m := by
  by_cases ha : gaugeDensity β U = 0
  · simp [density,ha]
  have hv := Complex.conj_eq_iff_re.mp (vacuum_real β U m e ha)
  have h : ‖vacuum U m‖ = (vacuum U m).re := by
    exact (congrArg norm hv).symm.trans
      (Complex.norm_of_nonneg (vacuum_nonnegative β U e ha m hm))
  rw [density,zero_pressure β U m ha hp,h,Complex.ofReal_mul,hv]

#print axioms XuGap.WardGram.zero_power
#print axioms XuGap.WardGram.zero_pressure
#print axioms XuGap.WardGram.zero_cast

end XuGap.WardGram
