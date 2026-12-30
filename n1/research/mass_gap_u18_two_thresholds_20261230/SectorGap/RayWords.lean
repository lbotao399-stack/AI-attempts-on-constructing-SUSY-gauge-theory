import SectorGap.RayOrigin
import LatticeDag.Names

/-!
# A single joint matrix test on the finite law

The two scalar slots are the prescribed chiral names. Each entry is
sampled along the time axis. A width, a period and a cutoff may depend
on the entry, separation and precision, in that order of limits.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Point LatticeDag.FieldNodes

variable {tr : Trajectory} {R : Renormalization tr} {n : Names}
    {G : Points} {o : Ops}

def Ray (R : Renormalization tr) (n : Names) : Prop :=
  ∀ s : Selection R, ∃ V L, valid V L ∧ V 0 = n.φ ∧ V 1 = n.φb ∧ L 0 1 ≠ 0 ∧
    ∀ a b, ∀ ε > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ᶠ z in layers,
      dist (weight d a b * sample (R.sub s.p s.c s.hp s.hc) z 2
        (axis 0 d) ![V a,V b]) (L a b) ≤ ε

theorem Ray.extract (h : Ray R n) (s : Selection R) (p : PointClauses s.S G o) :
    ∃ V L, valid V L ∧ V 0 = n.φ ∧ V 1 = n.φb ∧ L 0 1 ≠ 0 ∧ Trace G V L := by
  obtain ⟨V,L,valid,left,right,nz,tests⟩ := h s
  refine ⟨V,L,valid,left,right,nz,fun a b => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [self_mem_nhdsWithin,tests a b (ε/2) (half_pos he)] with d hd good
  have v := sample_limit s.limit p (axis_order (show 0 < d from hd)) ![V a,V b]
  have e := (v.const_mul (weight d a b)).dist (tendsto_const_nhds (x := L a b))
  exact (le_of_tendsto_of_frequently e good).trans_lt (half_lt_self he)

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.Ray.extract
