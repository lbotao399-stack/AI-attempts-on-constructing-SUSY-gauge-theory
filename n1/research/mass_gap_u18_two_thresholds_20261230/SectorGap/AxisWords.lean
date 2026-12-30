import SectorGap.RayWords

/-!
# Three entries of the finite mass-zero law

In order, measure the chiral–antichiral pair, the time component of
the axial current and one spatial component. None of the three nonzero
numbers is prescribed. The filter order is that of Ray.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Point LatticeDag.FieldNodes

def channels {L : Type} (φ φb : L) (R : Fin 4 → L) : Fin 6 → L :=
  ![φ,φb,R 0,R 1,R 2,R 3]

def list (n : Names) := channels n.φ n.φb n.R

structure Leading where
  scalar : ℂ
  time : ℂ
  space : ℂ
  scalar_ne : scalar ≠ 0
  time_ne : time ≠ 0
  space_ne : space ≠ 0

variable {tr : Trajectory} {R : Renormalization tr} {n : Names}

def Meets (s : Selection R) (n : Names) (a b : Fin 6) (z : ℂ) : Prop :=
  ∀ ε > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ᶠ t in layers,
    dist (weight d a b * sample (R.sub s.p s.c s.hp s.hc) t 2 (axis 0 d)
      ![list n a,list n b]) z ≤ ε

structure Readings (s : Selection R) (n : Names) (u : Leading) : Prop where
  scalar : Meets s n 0 1 u.scalar
  time : Meets s n 2 2 u.time
  space : Meets s n 3 3 u.space

def Three (R : Renormalization tr) (n : Names) : Prop :=
  ∀ s : Selection R, ∃ u, Readings s n u

theorem Meets.extract {s : Selection R} {a b : Fin 6} {z : ℂ} (h : Meets s n a b z)
    {G : Points} {o : Ops} (p : PointClauses s.S G o) :
    Tendsto (fun d => weight d a b * kernel G (list n) a b d) (𝓝[>] 0) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [self_mem_nhdsWithin,h (ε/2) (half_pos he)] with d hd good
  have v := sample_limit s.limit p (axis_order (show 0 < d from hd)) ![list n a,list n b]
  have e := (v.const_mul (weight d a b)).dist (tendsto_const_nhds (x := z))
  exact (le_of_tendsto_of_frequently e good).trans_lt (half_lt_self he)

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.Meets.extract
