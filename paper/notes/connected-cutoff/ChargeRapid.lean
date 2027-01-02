import ChargeTruncation
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Rapid Hilbert approximation for arbitrary Schwartz words and adjoints

Weak temperedness, Wightman adjunction, and the barrelled Schwartz topology
give the estimates also when all slots move with the cutoff.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Paper
open Filter
open scoped Topology SchwartzMap
noncomputable section
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)
local notation "Word" => List (Field × Test)

/-- Rapid approximation after any fixed field prefix. -/
def RapidWord (T : QuantumTheory) (x : ℕ → T.domain) (v : T.domain) : Prop :=
  ∀ (w : Word) (N : ℕ), Tendsto
    (fun R : ℕ => ((R:ℝ)+1)^N • ((T.word w (x R):T.H) - (T.word w v:T.H))) atTop (𝓝 0)

namespace RapidWord
variable {x y : ℕ → T.domain} {v u : T.domain}

theorem fixed (T : QuantumTheory) (v : T.domain) :
    RapidWord T (fun _ => v) v := by
  intro w N
  simp

theorem tendsto (hx : RapidWord T x v) (w : Word) :
    Tendsto (fun R => (T.word w (x R):T.H)) atTop (𝓝 (T.word w v:T.H)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [pow_zero,one_smul,norm_zero] using (hx w 0).norm

theorem norm_tendsto (hx : RapidWord T x v) (N : ℕ) :
    Tendsto (fun R : ℕ => ((R:ℝ)+1)^N * ‖(x R:T.H)-(v:T.H)‖) atTop (𝓝 0) := by
  have hh := (hx [] N).norm
  simp only [norm_smul,(show ∀ R : ℕ, ‖((R:ℝ)+1)^N‖ = ((R:ℝ)+1)^N from fun R => Real.norm_of_nonneg (by positivity)),
    norm_zero] at hh
  exact hh

theorem add (hx : RapidWord T x v) (hy : RapidWord T y u) :
    RapidWord T (fun R => x R + y R) (v+u) := by
  intro w N
  have ha (p q : T.domain) : T.word w (p+q) = T.word w p + T.word w q := by
    simpa using T.word_linear w 1 p q
  have hh := (hx w N).add (hy w N)
  rw [add_zero] at hh
  refine hh.congr (fun R => ?_)
  rw [ha,ha,Submodule.coe_add,Submodule.coe_add,← smul_add]
  congr 1
  abel

theorem rapid_smul (hx : RapidWord T x v) (a : ℂ) :
    RapidWord T (fun R => a • x R) (a • v) := by
  intro w N
  have hz : T.word w 0 = 0 := by
    have he := T.word_linear w 1 0 0
    rw [one_smul,add_zero,one_smul] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  have hs (p : T.domain) : T.word w (a • p) = a • T.word w p := by
    simpa [hz] using T.word_linear w a p 0
  have hh := (hx w N).const_smul a
  rw [smul_zero] at hh
  refine hh.congr (fun R => ?_)
  rw [hs,hs,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,← smul_sub,smul_comm]

private def prefixCLM (hw : IsWightman T) (w : Word) (l : Field) (ψ : T.domain) :
    Test →L[ℂ] T.H := by
  let F (f : Test) : T.H := T.word w (T.field l f ψ)
  have hl (z : ℂ) (f g : Test) : F (z • f + g) = z • F f + F g := by
    simp only [F,hw.linear,QuantumTheory.word_linear,Submodule.coe_add,Submodule.coe_smul_of_tower]
  have hz : F 0 = 0 := by
    have he := hl 1 0 0
    rw [one_smul,add_zero,one_smul] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  exact { toFun := F
          map_add' := fun f g => by simpa using hl 1 f g
          map_smul' := fun z f => by simpa [hz] using hl z f 0
          cont := hw.word_slot_continuous w l ψ }

theorem field (hx : RapidWord T x v) (hw : IsWightman T) (l : Field)
    {f : Test} {g : ℕ → Test}
    (hf : ∀ N : ℕ, Tendsto (fun R : ℕ => ((R:ℝ)+1)^N • (g R - f)) atTop (𝓝 0)) :
    RapidWord T (fun R => T.field l (g R) (x R)) (T.field l f v) := by
  intro w N
  letI := schwartz_barrelled Space
  let L (R : ℕ) := prefixCLM hw w l (x R)
  let A := prefixCLM hw w l v
  have hL (q : Test) : Tendsto (fun R => L R q) atTop (𝓝 (A q)) := by
    have he := hx.tendsto (w ++ [(l,q)])
    simp only [QuantumTheory.word,List.foldr_append,List.foldr_cons,List.foldr_nil] at he
    exact he
  have heq := (PolynormableSpace.banach_steinhaus (𝓕:=L)
    fun q => (hL q).isVonNBounded_range ℂ).equicontinuous (0:Test)
  have ht : Tendsto (fun R : ℕ => L R (((R:ℝ)+1)^N • (g R - f))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(hf N).eventually
      (Metric.equicontinuousAt_iff_right.mp heq ε hε)] with R hR
    simpa only [Function.comp_apply,map_zero,dist_comm] using hR R
  have ht' : Tendsto (fun R : ℕ => ((R:ℝ)+1)^N • (L R f - A f)) atTop (𝓝 0) := by
    have he := hx (w ++ [(l,f)]) N
    simp only [QuantumTheory.word,List.foldr_append,List.foldr_cons,List.foldr_nil] at he
    exact he
  have hh := ht.add ht'
  rw [add_zero] at hh
  refine hh.congr (fun R => ?_)
  rw [(L R).map_smul_of_tower,map_sub,← smul_add,sub_add_sub_cancel]
  rfl

end RapidWord
end
end Paper
