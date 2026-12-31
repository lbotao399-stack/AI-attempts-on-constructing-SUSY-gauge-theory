import ChargeLimit.HeatSeparation
import Mathlib.Analysis.Complex.Schwarz

/-! Interior semigroup of translations in the forward tube. The
estimate for a spatial displacement follows from the Schwarz lemma
on a single complex line. No generator or boundary derivative is used. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes Physical
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Complex Metric
abbrev Three := EuclideanSpace ℝ (Fin 3)
abbrev Four := Fin 4 → ℂ
abbrev EndOp (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

def vectorIm (z : Four) : X := WithLp.toLp 2 fun μ => (z μ).im
def future : Set Four := {z | strictFuture (vectorIm z)}
def tick (s : ℝ) : Four := fun μ => ((atTime s μ : ℝ) : ℂ) * I
def locate (a : Three) : Four := fun μ => ((point a.ofLp μ : ℝ) : ℂ)

lemma future_open : IsOpen future := by
  have hc : Continuous vectorIm := by unfold vectorIm; fun_prop
  have hq : Continuous (fun x : X => lorentzForm x x) := by
    unfold lorentzForm
    fun_prop
  exact ((isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3)).inter
    (isOpen_lt continuous_const hq)).preimage hc

lemma vectorIm_add (z w : Four) : vectorIm (z+w) = vectorIm z + vectorIm w := by
  ext; simp [vectorIm]

lemma vectorIm_sub (z w : Four) : vectorIm (z-w) = vectorIm z - vectorIm w := by
  ext; simp [vectorIm]

lemma future_add_mem {z w : Four} (hz : z ∈ future) (hw : w ∈ future) : z+w ∈ future := by
  change strictFuture (vectorIm (z+w))
  rw [vectorIm_add]
  exact future_add hz (weak_iff.mpr (strictFuture.gap hw).le)

lemma tick_add (s t : ℝ) : tick (s+t) = tick s + tick t := by
  funext μ
  by_cases h : μ = 3 <;> simp [tick,atTime,h,add_mul]

@[simp] lemma tick_zero : tick 0 = 0 := by ext; simp [tick,atTime]

@[simp] lemma tick_im (s : ℝ) : vectorIm (tick s) = atTime s := by
  ext; simp [vectorIm,tick]

@[simp] lemma locate_zero : locate 0 = 0 := by
  funext μ
  change ((point 0 μ : ℝ) : ℂ) = 0
  simp

lemma locate_continuous : Continuous locate := by
  have h : Continuous (fun a : Three => point a.ofLp) :=
    contDiff_point.continuous.comp (PiLp.continuous_ofLp 2 _)
  unfold locate
  exact continuous_pi fun μ => continuous_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) μ).comp h)

lemma tick_future {t : ℝ} (ht : 0 < t) : tick t ∈ future := by
  change strictFuture (vectorIm (tick t))
  rw [tick_im]
  exact time_future ht

lemma line_future {t : ℝ} {a : Three} {s : ℂ} (h : ‖s‖ * ‖a‖ < t) :
    tick t + s • locate a ∈ future := by
  have he : spacePart (vectorIm (tick t + s • locate a)) = s.im • a := by
    rw [vectorIm_add,tick_im]
    change spacePart (atTime t) + spacePart (vectorIm (s • locate a)) = _
    rw [time_space,zero_add]
    ext i
    simp [spacePart,vectorIm,locate]
  have ht : vectorIm (tick t + s • locate a) 3 = t := by
    simp [vectorIm,locate,tick]
  apply strict_iff.mpr
  rw [ht,he,norm_smul,Real.norm_eq_abs]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_im_le_norm s) (norm_nonneg _)) h

lemma spatial_future {t : ℝ} (ht : 0 < t) (a : Three) : tick t + locate a ∈ future := by
  change strictFuture (vectorIm _)
  have h : vectorIm (locate a) = 0 := by ext; simp [locate,vectorIm]
  rw [vectorIm_add,h,add_zero,tick_im]
  exact time_future ht

structure Flow (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  act : Four → EndOp E
  holomorphic : DifferentiableOn ℂ act future
  contract : ∀ z ∈ future, ‖act z‖ ≤ 1
  join : ∀ z ∈ future, ∀ w ∈ future, act (z+w) = act z * act w

namespace Flow
variable (K : Flow E)

def spatial (t : ℝ) (a : Three) := K.act (tick t + locate a)

lemma spatial_norm {t : ℝ} (ht : 0 < t) (a : Three) : ‖K.spatial t a‖ ≤ 1 :=
  K.contract _ (spatial_future ht a)

lemma spatial_continuous {t : ℝ} (ht : 0 < t) : Continuous (K.spatial t) :=
  K.holomorphic.continuousOn.comp_continuous
    (continuous_const.add locate_continuous) (spatial_future ht)

theorem displacement {t : ℝ} (ht : 0 < t) (a : Three) :
    ‖K.spatial t a - K.act (tick t)‖ ≤ 2 * ‖a‖ / t := by
  have hb := K.contract _ (tick_future ht)
  have hu : ‖K.spatial t a - K.act (tick t)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [K.spatial_norm ht a])
  by_cases ha : a = 0
  · simp [ha,spatial]
  rcases lt_or_ge ‖a‖ t with hs|hs
  · let Z (s : ℂ) := tick t + s • locate a
    have hd : Differentiable ℂ Z := by unfold Z; fun_prop
    have hp := norm_pos_iff.mpr ha
    have hm : MapsTo Z (ball 0 (t/‖a‖)) future :=
      fun s h => line_future ((lt_div_iff₀ hp).mp (mem_ball_zero_iff.mp h))
    have hi : (1:ℂ) ∈ ball 0 (t/‖a‖) := by
      rw [mem_ball_zero_iff,norm_one,lt_div_iff₀ hp,one_mul]
      exact hs
    have hc : MapsTo (K.act ∘ Z) (ball 0 (t/‖a‖)) (closedBall ((K.act ∘ Z) 0) 2) := by
      intro s h
      rw [mem_closedBall,dist_eq_norm_sub,Function.comp_apply,Function.comp_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [show Z 0 = tick t by simp [Z]]
      linarith [K.contract _ (hm h)]
    have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (K.holomorphic.comp hd.differentiableOn hm) hc hi
    simpa [Function.comp,Z,dist_eq_norm_sub,spatial,div_div_eq_mul_div] using he
  exact hu.trans ((le_div_iff₀ ht).mpr (by gcongr))

end Flow
end ChargeLimit.Heat
