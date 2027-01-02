import RegionalLaw.Run

/-! Exponential decay on any forcing event. The input price is localized on the recursively determined predecessor and all costs belong to the same literal run. -/
namespace XuGap.RegionalLaw
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
open BlockNoise (push Transition)
open WilsonMoment (test test_cont compact_int)
open PhysicalComparison (energy)
open PatchGap (Plaquette)
variable {n m : ℕ} (P : Config n → Config m → ℝ) (law : Transition P)
variable [NeZero n] [NeZero m]
    {I : Finset (Plaquette n)} {O : Finset (Plaquette m)}
    {a b c : ℝ}
variable {d : ℕ} {A B H : ℝ}
variable (x : Run d P I O H A B)
    {r : ℝ} (hr : 0 ≤ r) (rh : r ≤ H)
    (event : Set (Config m)) (he : MeasurableSet event)
    {z : ℝ} (force : ∀ V ∈ event, z ≤ energy V O)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) (hf : Integrable f (linkMeasure n))

include x hr rh he force in
theorem conditional (U : Config n) :
    (∫ V in event, P U V ∂linkMeasure m) ≤
      Real.exp (r*(B+A*energy U I-z)) := by
  have t := BlockNoise.chain (estimate x).chain
  refine (WilsonMoment.tail_bound O (BlockNoise.outgoing P t U) (fun V => (t.pos U V).le)
    event he force hr (mul (BlockNoise.outgoing P t U) (test_cont _ _))
    ((estimate x).moment r hr rh U)).trans (le_of_eq ?_)
  rw [test,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

include x hr rh he force hf in
theorem signed :
    (∫ V in event, ‖push P f V‖ ∂linkMeasure m) ≤
      Real.exp (r*(B-z)) * ∫ U, ‖f U‖ * test (r*A) I U ∂linkMeasure n := by
  have t := BlockNoise.chain (estimate x).chain
  have h := (BlockNoise.propagate P t f hf).norm
  refine (WilsonMoment.tail_bound O h (fun _ => norm_nonneg _) event he force hr
    (mul h (test_cont _ _)) (absolute P t f hf ((estimate x).moment r hr rh))).trans
      (le_of_eq ?_)
  rw [mul_right_comm,← Real.exp_add,sub_eq_add_neg,mul_add r B,mul_neg]

include x hr rh he force in
theorem unmarked {v : Config n → ℝ} (hv : Integrable v (linkMeasure n)) (hn : 0 ≤ v) :
    (∫ V in event, push P v V ∂linkMeasure m) ≤
      Real.exp (r*(B-z)) * ∫ U, v U * test (r*A) I U ∂linkMeasure n := by
  have t := BlockNoise.chain (estimate x).chain
  have h := BlockNoise.propagate P t v hv
  refine (WilsonMoment.tail_bound O h (BlockNoise.preserves_order P t v hn) event he force hr
    (mul h (test_cont _ _)) (positive P t ((estimate x).moment r hr rh) hv hn)).trans
      (le_of_eq ?_)
  rw [mul_right_comm,← Real.exp_add,sub_eq_add_neg,mul_add r B,mul_neg]

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.conditional
#print axioms XuGap.RegionalLaw.signed
#print axioms XuGap.RegionalLaw.unmarked
