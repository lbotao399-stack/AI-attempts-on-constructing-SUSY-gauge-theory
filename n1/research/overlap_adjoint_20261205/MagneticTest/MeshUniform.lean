import MeshEnvelopes

/-!
# Both smooth envelopes converge uniformly, including across all seams
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
variable [NeZero n] {m : ℕ} {s t r : ℝ}
open Metric
variable {f g : MagCoord → ℝ}

variable (P : Sampler f) (B : Bool)

theorem mesh_uniform (c : Continuous f) (p : isPeriodic f) {ε : ℝ} (a : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ y, |P.read B (k+3) y - f y| ≤ ε := by
  let T := cthickening 1 (Set.Icc (0:MagCoord) 1)
  have e : IsCompact T := isCompact_Icc.cthickening
  obtain ⟨δ,d,b⟩ := Metric.uniformContinuousOn_iff.mp (e.uniformContinuousOn_of_continuous
    c.continuousOn) ε a
  filter_upwards [mesh_resolution.eventually (gt_mem_nhds (show 0 < (1:ℝ) from one_pos)),
    mesh_resolution.eventually (gt_mem_nhds (half_pos d))] with k h₁ h₂
  have hk : 2 < k+3 := by omega
  intro y
  have z : P.read B (k+3) y - f y =
      ∑ u : FlatSite (k+3), (P.coeff B u - f y) * meshCell (k+3) (meshPoint u) y := by
    simp only [Sampler.read,interpolate,sub_mul,sum_sub_distrib,←mul_sum,mesh_sum hk,mul_one]
  rw [z]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show (∑ u : FlatSite (k+3), ε*meshCell (k+3) (meshPoint u) y) = ε by
    rw [←mul_sum,mesh_sum hk,mul_one]).le
  apply sum_le_sum
  intro u _
  by_cases r : meshCell (k+3) (meshPoint u) y = 0
  · simp [r]
  rw [abs_mul,abs_of_nonneg (mesh_nonneg hk _ _)]
  apply mul_le_mul_of_nonneg_right _ (mesh_nonneg hk _ _)
  obtain ⟨v,hv,h⟩ := mesh_lift hk p r
  have l := mem_closedBall.mp (P.within B (k+3) (meshPoint u))
  have m := mem_closedBall.mp hv
  have hm := mem_cthickening_of_dist_le _ _ 1 _ (mesh_inside u) (m.trans h₁.le)
  have hl := mem_cthickening_of_dist_le _ _ 1 _ (mesh_inside u) (l.trans h₁.le)
  rw [Sampler.coeff,←h,←Real.dist_eq]
  exact (b _ hl _ hm ((dist_triangle_right _ _ (meshPoint u)).trans_lt
    ((add_lt_add (l.trans_lt h₂) (m.trans_lt h₂)).trans_eq (add_halves δ)))).le

theorem mesh_converges (c : Continuous f) (p : isPeriodic f) (S : MagneticScales) :
    Tendsto (fun k => profileMass S (P.read B (k+3))) atTop (𝓝 (profileMass S f)) := by
  apply Tendsto.const_mul
  apply Metric.tendsto_nhds.mpr
  intro ε a
  filter_upwards [mesh_uniform P B c p (half_pos a)] with k h
  have i : IntegrableOn (P.read B (k+3)) (Set.Icc (0:MagCoord) 1) :=
    (interpolate_regular (by omega : 2 < k+3) _).continuous.continuousOn.integrableOn_compact isCompact_Icc
  have j : IntegrableOn f (Set.Icc (0:MagCoord) 1) := c.continuousOn.integrableOn_compact isCompact_Icc
  letI : IsFiniteMeasure (volume.restrict (Set.Icc (0:MagCoord) 1)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  rw [dist_eq_norm,←integral_sub i j]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C:=ε/2)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x))
  simpa [Measure.real,Real.volume_Icc_pi] using half_lt_self a

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mesh_uniform
#print axioms XuGap.MagneticGrid.mesh_converges
