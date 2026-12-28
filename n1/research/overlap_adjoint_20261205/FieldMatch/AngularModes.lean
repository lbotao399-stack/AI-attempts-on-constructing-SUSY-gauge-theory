import SphereCoverage
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Recovering a finite angular coefficient from strictly ordered endpoints

Only the continuous, exchange-even, mean-zero coefficient is evaluated
on the equator. The Euclidean operator product stays at nonzero time.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500


open Metric
variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℂ A]

structure SphereModes (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] where
  ev : Momentum → A
  regular : ContinuousOn ev (sphere 0 1)
  even : ∀ w, ‖w‖ = 1 → ev (-w) = ev w
  zero : (∫ w, ev w ∂direction_law) = 0
  total : ∀ v : A, (∀ w, ‖w‖ = 1 → ⟪v,ev w⟫_ℂ = 0) → v = 0

variable (D : SphereModes A)

def SphereModes.difference (D : SphereModes A) (a : SphereArc) : A :=
  D.ev (a.w 1) - D.ev (a.w 0)

theorem equator_limit (w : Momentum) (hw : ‖w‖ = 1) (hz : w 0 = 0) :
    ∃ f : ℝ → Momentum, Tendsto f (𝓝[>] (0:ℝ)) (𝓝 w) ∧
      ∀ r : ℝ, 0 < r → ‖f r‖ = 1 ∧ 0 < f r 0 := by
  let v := EuclideanSpace.single (0:Fin 4) (1:ℝ)
  let c := fun r : ℝ => w + r • v
  refine ⟨fun r => radial (c r),?_,?_⟩
  · have h : Continuous c := by unfold c; fun_prop
    have k : ContinuousAt (fun r => radial (c r)) 0 :=
      (h.norm.continuousAt.inv₀ (by simp [c,hw])).smul h.continuousAt
    have g := k.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rwa [show radial (c 0) = w by simp [c,radial,hw]] at g
  intro r hr
  have h : 0 < c r 0 := by simp [c,v,EuclideanSpace.single_apply,hz,hr]
  have n : 0 < ‖c r‖ := norm_pos_iff.mpr (fun g => h.ne' (by rw [g]; rfl))
  exact ⟨by change ‖radial (c r)‖ = 1; rw [radial,norm_smul,Real.norm_of_nonneg (inv_pos.mpr n).le,inv_mul_cancel₀ n.ne'],
    mul_pos (inv_pos.mpr n) h⟩

omit [FiniteDimensional ℂ A] in
theorem SphereModes.integrable : Integrable D.ev direction_law := by
  letI := direction_prob
  have h := D.regular.integrableOn_compact (isCompact_sphere (0:Momentum) 1)
    (μ := direction_law)
  have hm : sphere (0:Momentum) 1 ∈ ae direction_law :=
    direction_support.mono fun w hw => by simpa [mem_sphere] using hw.1
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (s := sphere (0:Momentum) 1) hm] at h

theorem SphereModes.annihilator (v : A)
    (h : ∀ a : SphereArc, ⟪v,D.difference a⟫_ℂ = 0) : v = 0 := by
  let o := EuclideanSpace.single (0:Fin 4) (1:ℝ)
  have u : ‖o‖ = 1 := by simp [o,EuclideanSpace.norm_single]
  have p : 0 < o 0 := by simp [o,EuclideanSpace.single_apply]
  let L := innerSL ℂ v
  have upper (w : Momentum) (hw : ‖w‖ = 1) (pw : 0 < w 0) :
      L (D.ev w) = L (D.ev o) := by
    obtain ⟨a,ha,hb⟩ := upper_arc u hw p pw
    have e : L (D.ev (a.w 1) - D.ev (a.w 0)) = 0 := h a
    rwa [ha,hb,map_sub,sub_eq_zero] at e
  have sides (w : Momentum) (hw : ‖w‖ = 1) (pw : w 0 ≠ 0) :
      L (D.ev w) = L (D.ev o) := by
    rcases lt_or_gt_of_ne pw with hn|hp
    · rw [← D.even w hw]
      exact upper _ (by simpa using hw) (neg_pos.mpr hn)
    exact upper w hw hp
  have zero : L (D.ev o) = 0 := by
    letI := FiniteDimensional.complete ℂ A
    letI := direction_prob
    have eq : (fun w => L (D.ev w)) =ᵐ[direction_law] (fun _ => L (D.ev o)) :=
      direction_support.mono fun _ hw => sides _ hw.1 hw.2
    have hi := integral_congr_ae eq
    rw [L.integral_comp_comm D.integrable,D.zero,map_zero] at hi
    simpa using hi.symm
  apply D.total v
  intro w hw
  by_cases hz : w 0 = 0
  · obtain ⟨f,a,b⟩ := equator_limit w hw hz
    have c : Tendsto f (𝓝[>] (0:ℝ)) (𝓝[sphere 0 1] w) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨a,?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      simpa [mem_sphere] using (b r hr).1
    have he := L.continuous.continuousAt.tendsto.comp
      ((D.regular w (by simpa [mem_sphere] using hw)).tendsto.comp c)
    apply tendsto_nhds_unique he
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ((upper _ (b r hr).1 (b r hr).2).trans zero).symm
  exact (sides w hw hz).trans zero

theorem SphereModes.represent (x : A) :
    ∃ c : SphereArc →₀ ℂ, (c.sum fun i a => a • D.difference i) = x := by
  apply Finsupp.mem_span_range_iff_exists_finsupp.mp
  let U := Submodule.span ℂ (Set.range D.difference)
  obtain ⟨y,hy,z,hz,e⟩ := U.exists_add_mem_mem_orthogonal x
  have h : z = 0 := D.annihilator z fun a =>
    (U.mem_orthogonal' z).mp hz _ (Submodule.subset_span (Set.mem_range_self a))
  rw [e,h,add_zero]
  exact hy

#print axioms XuGap.EnergyUnits.equator_limit
#print axioms XuGap.EnergyUnits.SphereModes.integrable
#print axioms XuGap.EnergyUnits.SphereModes.annihilator
#print axioms XuGap.EnergyUnits.SphereModes.represent
end EnergyUnits
end XuGap
