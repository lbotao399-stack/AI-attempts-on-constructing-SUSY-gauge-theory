import ChargeLimit.OperatorMaximal
import ChargeLimit.GapAction

/-! The trace of the same mixed anticommutator controls the
four actions at once. The two diagonal current terms carry
the same normalization, also before removal of the heat. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

lemma trace_weights (μ : Fin 4) :
    mixedWeight 0 0 μ + mixedWeight 1 1 μ = if μ = 3 then 4 else 0 := by
  have e := Frames.trace_sigma μ 3
  rw [show sigma 3 = 1 by rfl,mul_one,Matrix.trace_fin_two] at e
  rw [mixedWeight,mixedWeight,← mul_add,e]
  split <;> norm_num

lemma trace_action (b : q.Built x) :
    q.anti 0 0 x + q.anti 1 1 x = (4:ℂ) • q.lower 3 x := by
  rw [b.close,b.close]
  simp only [Action.translation,LinearMap.sum_apply,LinearMap.smul_apply,
    ← Finset.sum_add_distrib,← add_smul,trace_weights,ite_smul,zero_smul]
  simp

namespace Gaps
variable (b : Calculus G S q χ) (h : MatesOn G S q ⊤)

include h in
lemma MatesOn.left (i : Fin 2) : Paired G S (q.left i) (q.right i) :=
  fun t ht x y => h t ht i x trivial y trivial

include h b

lemma Calculus.right (i : Fin 2) : Paired G S (q.right i) (q.left i) :=
  (h.left i).swap b.shifts b.gram.carrier

lemma Calculus.diagonal (ht : 0 < t) (i : Fin 2) (x : D) :
    heatEntry G S (q.right i x) t + heatEntry G S (q.left i x) t =
      (G x (S t 0 (q.anti i i x))).re := by
  simp only [heatEntry,Action.anti,LinearMap.add_apply,Module.End.mul_apply,
    ← b.shifts.translated_apply ht,map_add,add_re]
  simp only [b.shifts.translated_apply,h.left i t ht,b.right h i t ht]

theorem Calculus.energy (ht : 0 < t) (x : D) :
    (heatEntry G S (q.right 0 x) t + heatEntry G S (q.left 0 x) t) +
    (heatEntry G S (q.right 1 x) t + heatEntry G S (q.left 1 x) t) =
      4 * Jets.moment G S (q.lower 3) t x := by
  rw [b.diagonal h ht,b.diagonal h ht,← add_re,← b.shifts.translated_apply ht,
    ← b.shifts.translated_apply ht,← map_add,trace_action (b.built x),map_smul]
  simp [Jets.moment,b.shifts.translated_apply]

end Gaps
end ChargeLimit.Heat
