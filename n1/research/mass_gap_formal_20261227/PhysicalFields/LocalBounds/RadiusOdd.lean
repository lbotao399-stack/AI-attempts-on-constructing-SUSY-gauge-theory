import LocalBounds.FixedWindow

/-!
Covariance of the strict odd read under a fixed change of radius.
Reindexing e=u/r retains the same field, vacuum columns and short
time average. Only the kernel gains a constant complex multiplier.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4600

local notation "lo" => 𝓝[>] (0:ℝ)

variable {r u j L : ℝ}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {out : ℝ → H}

theorem Compose.radius_weight (hr : 0 < r) (hu : 0 < u) (j : ℝ) :
    Real.exp (-(Real.log (u/r)⁻¹ * j)) =
    Real.exp (-(Real.log u⁻¹ * j)) * Real.exp (-(Real.log r * j)) := by
  rw [← Real.exp_add,Real.log_inv,Real.log_inv,Real.log_div hu.ne' hr.ne']
  congr 1
  ring

def Compose.radiusOdd (hr : 1 ≤ r) (c : ℂ) (D : Timelike.OddPatch G H j out) :
    Timelike.OddPatch G H j (fun u => c • out (u/r)) :=
  let a := c * (Real.exp (-(Real.log r * j)) : ℂ)
  let h := zero_lt_one.trans_le hr
  { field := D.field
    L := D.L
    pos := D.pos
    raw := D.raw
    flow := D.flow
    bump := D.bump
    short := D.short
    smear := D.smear
    region := fun u => D.region (u/r)
    meas := fun _ hu => D.meas _ (radius_le hr hu)
    origin := by
      intro u hu q hq
      obtain ⟨p,hp,hb,ha,hc,hm⟩ := D.origin _ (radius_le hr hu) q hq
      exact radius_origin hr hu.1 hp hb ha hc hm
    K := ‖a‖ * D.K
    kernel := fun u x => a * D.kernel (u/r) x
    orbit := fun u => D.orbit (u/r)
    strong := fun u => D.strong (u/r)
    test := by
      filter_upwards [(radius_limit h).eventually D.test] with u hu
      refine ⟨hu.1.const_mul a,?_⟩
      simp_rw [norm_mul]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hu.2 (norm_nonneg _)
    boost := by
      filter_upwards [self_mem_nhdsWithin,(radius_limit h).eventually D.boost] with u hu hv
      simp only [hv,radius_weight h (show 0 < u from hu),Complex.ofReal_mul,
        mul_smul,integral_smul]
      rw [smul_comm c]
      simp only [a,mul_smul] }

theorem Compose.odd_radius (hr : 1 ≤ r) (c : ℂ) (h : Timelike.OddRead G j out) :
    Timelike.OddRead G j (fun u => c • out (u/r)) := by
  obtain ⟨n,x,hx,eq⟩ := h
  refine ⟨n,fun i u => c • x i (u/r),fun i => (hx i).map (radiusOdd hr c),?_⟩
  filter_upwards [(radius_limit (zero_lt_one.trans_le hr)).eventually eq] with u hu
  rw [hu,Finset.smul_sum]

#print axioms XuGap.Compose.radius_weight
#print axioms XuGap.Compose.odd_radius
end XuGap
