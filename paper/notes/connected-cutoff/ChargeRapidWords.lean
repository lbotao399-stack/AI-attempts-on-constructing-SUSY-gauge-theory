import ChargeRapid

/-! # The word and its adjoint can be truncated simultaneously -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper
open Filter
open scoped Topology SchwartzMap
noncomputable section
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)
local notation "Word" => List (Field × Test)

namespace RapidWord

theorem sum {ι : Type} (s : Finset ι) {x : ι → ℕ → T.domain} {v : ι → T.domain}
    (hx : ∀ i, RapidWord T (x i) (v i)) :
    RapidWord T (fun R => ∑ i ∈ s, x i R) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using fixed T (0:T.domain)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hx i).add ih

theorem adjField {x : ℕ → T.domain} {v : T.domain} (hx : RapidWord T x v)
    (hw : IsWightman T) (l : Field) (f : Test) :
    RapidWord T (fun R => T.chargeAdjField l (truncateChargeTest R f) (x R))
      (T.chargeAdjField l f v) := by
  let c : Test →L[ℝ] Test := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hc (N : ℕ) :
      Tendsto (fun R : ℕ => ((R:ℝ)+1)^N • (c (truncateChargeTest R f) - c f)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_zero,map_smul,map_sub] using
      ((c.continuous.tendsto _).comp (truncateChargeTest_rapid f N))
  simp only [QuantumTheory.chargeAdjField,LinearMap.sum_apply,LinearMap.smul_apply]
  exact sum Finset.univ fun m => (hx.field hw m hc).rapid_smul (conjugation l m)

theorem adjWord {x : ℕ → T.domain} {v : T.domain} (hx : RapidWord T x v)
    (hw : IsWightman T) (w : Word) :
    RapidWord T (fun R => T.chargeAdjWord (truncateChargeWord R w) (x R))
      (T.chargeAdjWord w v) := by
  induction w generalizing x v with
  | nil => exact hx
  | cons p w ih =>
    obtain ⟨l,f⟩ := p
    exact ih (hx.adjField hw l f)

theorem word {x : ℕ → T.domain} {v : T.domain} (hx : RapidWord T x v)
    (hw : IsWightman T) (w : Word) :
    RapidWord T (fun R => T.word (truncateChargeWord R w) (x R)) (T.word w v) := by
  induction w with
  | nil => exact hx
  | cons p w ih =>
    obtain ⟨l,f⟩ := p
    exact ih.field hw l (truncateChargeTest_rapid f)

end RapidWord
end
end Paper
