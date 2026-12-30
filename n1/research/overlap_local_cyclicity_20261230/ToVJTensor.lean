import ToVJClaim
import FdSharpWeight

/-! Smooth compact tensor tests exist for every compact spatial profile. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords

def window (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / ((n:ℝ)+1) / 2,1 / ((n:ℝ)+1),by positivity,half_lt_self (by positivity)⟩

theorem pulses : Pulse (fun n => (window n).normed volume) := by
  refine ⟨fun n => (window n).contDiff_normed,fun n => (window n).hasCompactSupport_normed,
    fun n => (window n).nonneg_normed,fun n => (window n).integral_normed,?_⟩
  intro ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hn
  intro t ht
  have m : t ∈ Function.support ((window n).normed volume) := ht
  rw [(window n).support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at m
  exact m.trans hn

theorem decompose (x : E4) : planeEmbed (fun i => x i.succ) + clock (x 0) = x := by
  ext i
  cases i using Fin.cases with
  | zero => rw [PiLp.add_apply,embed_zero,clock_component,zero_add]
  | succ i => simp [PiLp.add_apply,embed_succ,clock,EuclideanSpace.single_apply]

theorem tensor : TensorClaim := by
  refine ⟨⟨_,pulses⟩,?_⟩
  intro η h n g hg
  let f := fun x : E4 => (η n (x 0) : ℂ) * g (fun i => x i.succ)
  have c : HasCompactSupport f := by
    have k : IsCompact (tsupport (η n) ×ˢ tsupport g) := (h.compact n).prod hg
    refine HasCompactSupport.of_support_subset_isCompact
      (k.image (f := fun v => planeEmbed v.2 + clock v.1)
        ((planeEmbed.continuous.comp continuous_snd).add (clock_cont.comp continuous_fst))) ?_
    intro x hx
    refine ⟨(x 0,fun i => x i.succ),⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩,decompose x⟩
    · exact fun a => hx (by simp [f,a])
    exact fun a => hx (by simp [f,a])
  have d : ContDiff ℝ ∞ f := by
    have j (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => x i) :=
      (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff
    exact (Complex.ofRealCLM.contDiff.comp ((h.smooth n).comp (j 0))).mul
      (g.smooth'.comp (contDiff_pi.mpr fun i => j i.succ))
  refine ⟨c.toSchwartzMap d,c,fun t => ?_⟩
  ext y
  rw [slice_apply,SchwartzMap.smul_apply,smul_eq_mul]
  change f (planeEmbed y + clock t) = _
  unfold f
  rw [PiLp.add_apply,embed_zero,zero_add,clock_component]
  have e : (fun i : Fin 3 => (planeEmbed y + clock t) i.succ) = y := by
    funext i
    simp [embed_succ,clock,EuclideanSpace.single_apply]
  rw [e]

#print axioms GapWords.window
#print axioms GapWords.pulses
#print axioms GapWords.decompose
#print axioms GapWords.tensor
end GapWords
