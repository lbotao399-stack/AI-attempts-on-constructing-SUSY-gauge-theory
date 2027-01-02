import BlockNoise.Strict

/-! Compose successive transitions by integrating the full intermediate link array. Bounds of the final step survive unchanged, without multiplying the constants of earlier steps. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable {n m : ℕ} (P : Config n → Config m → ℝ)
variable {k : ℕ} (Q : Config m → Config k → ℝ) (t : Transition P) (s : Transition Q)

def compose (U : Config n) : Config k → ℝ := push Q (P U)

include t in
theorem outgoing (U : Config n) : Integrable (P U) (linkMeasure m) := by
  haveI := finite m
  exact (t.section_cont U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include t s in
theorem compose_bounds (b c : ℝ) (lo : ∀ V W, b ≤ Q V W) (hi : ∀ V W, Q V W ≤ c)
    (U : Config n) (W : Config k) : b ≤ compose P Q U W ∧ compose P Q U W ≤ c := by
  have a := sandwich Q s (P U) (outgoing P t U) (fun V => (t.pos _ V).le) b c lo hi W
  rwa [t.total,mul_one,mul_one] at a

include t s in
theorem compose_measurable : Measurable (Function.uncurry (compose P Q)) := by
  haveI := finite m
  let f := fun z : (Config n × Config k) × Config m => Q z.2 z.1.2 * P z.1.1 z.2
  have e : Measurable f :=
    (s.joint.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
      (t.joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (e.stronglyMeasurable.integral_prod_right' (ν:=linkMeasure m)).measurable

include t s in
theorem next : Transition (compose P Q) where
  joint := compose_measurable P Q t s
  section_cont U := regular Q s _ (outgoing P t U)
  pos U W := strict Q s _ (outgoing P t U)
    (fun V => (t.pos _ V).le) ((t.total U).symm ▸ zero_lt_one) W
  total U := (preserve Q s _ (outgoing P t U)).trans (t.total U)
  bounded := by
    obtain ⟨C,h⟩ := s.bounded
    exact ⟨C,fun U W => (compose_bounds P Q t s 0 C (fun V W => (s.pos V W).le) h U W).2⟩

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.compose
#print axioms XuGap.BlockNoise.outgoing
#print axioms XuGap.BlockNoise.compose_bounds
#print axioms XuGap.BlockNoise.compose_measurable
#print axioms XuGap.BlockNoise.next
