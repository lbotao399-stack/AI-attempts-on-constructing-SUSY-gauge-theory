import ChargeLimit.StepCalculus

/-! Matching Euclidean steps determine the full tube action,
including on a space where the heat need not recover every vector. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}
variable {J : ℝ → Three → EndOp E}

open Ordered Physical
variable {L : Flow E} {z : Four}

lemma upper_convex : Convex ℝ Glue.upper := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y).im
  rw [add_im,smul_im,smul_im,smul_eq_mul,smul_eq_mul]
  change 0 < x.im at hx
  change 0 < y.im at hy
  rcases ha.eq_or_lt with he|he
  · subst a
    simpa [show b = 1 by simpa using hab] using hy
  exact add_pos_of_pos_of_nonneg (mul_pos he hx) (mul_nonneg hb hy.le)

namespace Matches
variable (m : Matches J K) (n : Matches J L)
include m n

omit [CompleteSpace E] in
lemma time (ht : 0 < t) : K.act (tick t) = L.act (tick t) := by
  simpa [Flow.spatial] using (m t ht 0).trans (n t ht 0).symm

lemma complex_time {w : ℂ} (hw : w ∈ Glue.upper) :
    K.act (timeLine w) = L.act (timeLine w) := by
  have ht : Tendsto (fun n => ((1 + node n : ℝ) : ℂ) * I) atTop (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa using (((nodes_tend.const_add (1:ℂ)).mul_const I))
    change ((1 + node n : ℝ) : ℂ) * I ≠ I
    rw [ofReal_add,ofReal_one,add_mul,one_mul]
    exact fun he => (mul_ne_zero (ofReal_ne_zero.mpr (node_pos n).ne') I_ne_zero)
      (add_eq_left.mp he)
  ext v
  have he : ∃ᶠ s in 𝓝[≠] I, K.act (timeLine s) v = L.act (timeLine s) v := by
    apply ht.frequently
    exact (Eventually.of_forall fun k => by
      rw [timeLine_tick,m.time n (add_pos one_pos (node_pos k))]).frequently
  exact ((K.vertical v).analyticOnNhd Glue.open_upper).eqOn_of_preconnected_of_frequently_eq
    ((L.vertical v).analyticOnNhd Glue.open_upper) upper_convex.isPreconnected
    (show I ∈ Glue.upper by change 0 < I.im; simp) he hw

lemma fronts (ht : 0 < t) (x : X) : K.move t x = L.move t x := by
  have hs := half_pos ht
  have he : K.move (t/2) (point (space x)) = L.move (t/2) (point (space x)) :=
    (m _ hs (WithLp.toLp 2 (space x))).trans (n _ hs (WithLp.toLp 2 (space x))).symm
  have hu := m.complex_time n (w:=((x 3:ℂ) + (↑(t/2:ℝ))*I)) (by
    change 0 < (_ : ℂ).im
    simpa)
  simp only [timeLine_front,add_im,ofReal_im,mul_im,ofReal_re,I_im,mul_one,
    add_zero,zero_add,add_re,mul_re,I_re,mul_zero,sub_zero] at hu
  have hv : K.move (t/2) (atTime (x 3)) = L.move (t/2) (atTime (x 3)) := hu
  have hmm := congrArg₂ (· * ·) he hv
  rwa [K.move_mul hs hs,L.move_mul hs hs,add_halves,point_atTime] at hmm

theorem unique (hz : z ∈ future) : K.act z = L.act z := by
  obtain ⟨x,y,he⟩ := decomposition z
  rw [← he] at hz ⊢
  ext u
  apply ext_inner_left ℂ
  intro v
  let P := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ E u)
  refine identify (along_line K P (front_mem one_pos x) hz)
    (along_line L P (front_mem one_pos x) hz) ?_
  intro r
  simp only [straight_real]
  exact congrArg P (m.fronts n one_pos _)

end Matches
end ChargeLimit.Heat
