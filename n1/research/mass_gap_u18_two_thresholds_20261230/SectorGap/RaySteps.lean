import SectorGap.RayOrigin
import SectorGap.PointDistances

/-!
# All four limits from the time-axis profile

The normalized distances are 2, 1, 1+r and 1. The first contributes
the factor 1/64. The others use the original matrix.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Point LatticeDag.FieldNodes

variable {G : Points} {V : Fin 6 → Label} {L : Six}

theorem Trace.limits (h : Trace G V L) (k : Fin 4) (a b : Fin 6) :
    Tendsto (fun q => weight (mesh (big q) (tiny q) k) a b *
      kernel G V a b (gap (big q) (tiny q) k)) atTop (𝓝 (values L k a b)) := by
  have q2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have q1 : Tendsto (fun q => 1 + big q) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_nhdsWithin_iff.mp big_limit).1.const_add 1
  fin_cases k
  · have t := scale_limit big_limit (by norm_num : (0 : ℝ) < 2) q2 (h a b)
    have e : ((↑(2 : ℝ) : ℂ)⁻¹ ^ 6) = (1 / 64 : ℂ) := by norm_num
    rw [e] at t
    refine t.congr fun q => ?_
    change weight (big q) a b * kernel G V a b (big q * 2) =
      weight (big q) a b * kernel G V a b (2 * big q - 0)
    rw [mul_comm (big q),sub_zero]
  · refine ((h a b).comp big_limit).congr fun q => ?_
    change weight (big q) a b * kernel G V a b (big q) =
      weight (big q) a b * kernel G V a b (2*big q - big q)
    rw [two_mul,add_sub_cancel_right]
  · have t := scale_limit big_limit zero_lt_one q1 (h a b)
    simp only [Complex.ofReal_one,inv_one,one_pow,one_mul] at t
    refine t.congr fun q => ?_
    change weight (big q) a b * kernel G V a b (big q * (1 + big q)) =
      weight (big q) a b * kernel G V a b (big q + tiny q - 0)
    rw [tiny,sub_zero,mul_add,mul_one,sq]
  · refine ((h a b).comp tiny_limit).congr fun q => ?_
    change weight (tiny q) a b * kernel G V a b (tiny q) =
      weight (tiny q) a b * kernel G V a b (big q + tiny q - big q)
    rw [add_sub_cancel_left]

theorem Trace.steps (h : Trace G V L) (v : valid V L) (tr : TranslationClause G) :
    Nonempty (Steps (Profiles.evaluate G)) := by
  refine ⟨⟨fixed v,?_⟩⟩
  rintro ⟨k,a,b⟩
  refine (h.limits k a b).congr fun q => ?_
  have e := independent tr (later_time (big_small q).1 (tiny_small q).1 k) ![V a,V b]
  exact congrArg (weight (mesh (big q) (tiny q) k) a b * ·) e.symm

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.Trace.limits
#print axioms SectorGap.AxisTest.Trace.steps
