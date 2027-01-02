import TargetLocalNoise.Mass

/-! The deterministic term is multiplied by the original mass only, independently of the variation envelope. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {B V K : Ω → ℝ} {a : ℝ}
def priceAt (C L M A J a : ℝ) :=
  729 * M * ((720*C^3 + 2*C^2) * A / L^3 + 5048*a*J)

theorem numerical {M r s u v A J a : ℝ}
    (hm : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : 0 ≤ a) (hj : 0 ≤ J) (hu : u ≤ A + a*J) (hv : v ≤ J) :
    cost M r s a u v ≤ 729*M*((720*r^3+2*s^2)*A + 5048*a*J) := by
  have e : 720*r^3+2*s^2 ≤ 722 := by
    linarith [pow_le_one₀ hr hr' (n:=3),pow_le_one₀ hs hs' (n:=2)]
  unfold cost
  refine (add_le_add
    (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity))).trans ?_
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ M*a*J by positivity)]

theorem scale {M C L u v A J a : ℝ} (hl : 1 ≤ L) (hc : 0 ≤ C) (hc' : C ≤ L)
    (hm : 0 ≤ M) (ha : 0 ≤ a) (hA : 0 ≤ A) (hj : 0 ≤ J)
    (hu : u ≤ A + a*J) (hv : v ≤ J) :
    cost M (C/L) (C/L^2) a u v ≤ priceAt C L M A J a := by
  have hp : 0 < L := by linarith
  have he : C ≤ L^2 := hc'.trans (by nlinarith)
  refine (numerical hm (by positivity) ((div_le_one hp).mpr hc') (by positivity)
    ((div_le_one (by positivity : 0 < L^2)).mpr he) ha hj hu hv).trans ?_
  unfold priceAt
  gcongr
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hA (sq_nonneg C)) (sub_nonneg.mpr hl)]

end
end TargetLocalNoise

#print axioms TargetLocalNoise.priceAt
#print axioms TargetLocalNoise.numerical
#print axioms TargetLocalNoise.scale
