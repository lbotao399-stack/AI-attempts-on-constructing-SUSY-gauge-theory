import ChargeLimit.FlowApproximation
import ChargeLimit.HeatFixedLine

/-! A vertical strong boundary value at each real point forces
full translation covariance and joint strong boundary continuity. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

variable {K : Flow E} {t : ℝ}

def Realizes (R : Rep E) (K : Flow E) : Prop := ∀ x v,
  Tendsto (fun t => K.move t x v) (𝓝[>] 0) (𝓝 (R.U x v))

theorem Forward.realizes (hr : Forward R) : Realizes R hr.flow := hr.boundary

lemma coord_im (x : X) : vectorIm (coord x) = 0 := by ext; simp [vectorIm,coord]

lemma real_mem (hz : z ∈ future) (x : X) : z + coord x ∈ future := by
  change Tubes.strictFuture (vectorIm _)
  rw [vectorIm_add,coord_im,add_zero]
  exact hz

namespace Realizes
variable (h : Realizes R K)
include h

theorem translate (hz : z ∈ future) (x : X) :
    K.act (z + coord x) = R.op x * K.act z := by
  have hf : Tendsto (fun t => front t x + z) (𝓝[>] 0) (𝓝 (z + coord x)) := by
    have hu : Continuous fun t => front t x + z :=
      (tick_continuous.add continuous_const).add continuous_const
    simpa [front,add_comm] using (hu.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have ht := (K.holomorphic.continuousOn.continuousAt
    (future_open.mem_nhds (real_mem hz x))).tendsto.comp hf
  ext v
  refine tendsto_nhds_unique_of_eventuallyEq
    (((ContinuousLinearMap.apply ℂ E v).continuous.tendsto _).comp ht) (h x (K.act z v)) ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  change K.act (front s x + z) v = _
  rw [K.join _ (front_mem hs x) _ hz]
  rfl

lemma front (ht : 0 < t) (x : X) : K.move t x = R.op x * K.act (tick t) :=
  h.translate (tick_future ht) x

omit [CompleteSpace E] in
theorem recovery (v : E) :
    Tendsto (fun t => K.act (tick t) v) (𝓝[>] 0) (𝓝 v) := by simpa [R.zero] using h 0 v

theorem joint {ι : Type*} {b : Filter ι} {s : ι → ℝ} {x : ι → X} {y : X}
    (hs : Tendsto s b (𝓝[>] 0)) (hx : Tendsto x b (𝓝 y)) (v : E) :
    Tendsto (fun i => K.move (s i) (x i) v) b (𝓝 (R.U y v)) := by
  refine (((R.cont v).tendsto _).comp hx).congr_dist ?_
  have ht := (tendsto_const_nhds (x:=v)).dist ((h.recovery v).comp hs)
  rw [dist_self] at ht
  refine ht.congr' ?_
  filter_upwards [hs.eventually eventually_mem_nhdsWithin] with i hi
  rw [h.front hi]
  exact ((R.U (x i)).isometry.dist_eq _ _).symm

theorem axis {a : ℂ} (ha : a.im = 0) (v : E) :
    Tendsto (fun s => K.act (timeLine s) v) (𝓝[Glue.upper] a)
      (𝓝 (R.U (Physical.atTime a.re) v)) := by
  simp_rw [timeLine_front]
  exact h.joint (approach_im ha) ((Physical.contDiff_atTime.continuous.comp
    Complex.continuous_re).continuousWithinAt) v

end Realizes
end ChargeLimit.Heat
