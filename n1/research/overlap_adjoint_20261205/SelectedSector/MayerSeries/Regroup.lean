import MayerSeries.Normalized

/-! Regroup by any function of the actual finite selection. The series of absolute integrals also bounds the regrouped terms. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
open scoped ENNReal
variable {T X : Type} [MeasurableSpace X] {ν : Measure X} {F : T → X → ℂ}

theorem regroup [Countable T] {f : X → ℂ} (h : ∀ i, Integrable (F i) ν)
    (s : Summable (fun i => ∫ x, ‖F i x‖ ∂ν)) (a : ∀ x, HasSum (fun i => F i x) (f x))
    {B : Type} (key : T → B) :
    let block := fun b x => ∑' i : ↑(key ⁻¹' {b}), F i x
    (∀ b, Integrable (block b) ν) ∧
      (∀ b, (∫ x, block b x ∂ν) = ∑' i : ↑(key ⁻¹' {b}), ∫ x, F i x ∂ν) ∧
      HasSum (fun b => ∫ x, block b x ∂ν) (∫ x, f x ∂ν) ∧
      Summable (fun b => ∫ x, ‖block b x‖ ∂ν) ∧
      (∑' b, ∫ x, ‖block b x‖ ∂ν) ≤ ∑' i, ∫ x, ‖F i x‖ ∂ν := by
  let block := fun b x => ∑' i : ↑(key ⁻¹' {b}), F i x
  have one (b) := exchange (F:=fun i : ↑(key ⁻¹' {b}) => F i) (ν:=ν)
    (fun i => h i) (s.subtype _) (fun x => ((a x).summable.subtype _).hasSum)
  have e (b) : (∫ x, block b x ∂ν) = ∑' i : ↑(key ⁻¹' {b}), ∫ x, F i x ∂ν :=
    (one b).2.tsum_eq.symm
  have abs := s.hasSum.tsum_fiberwise key
  have le (b) : (∫ x, ‖block b x‖ ∂ν) ≤ ∑' i : ↑(key ⁻¹' {b}), ∫ x, ‖F i x‖ ∂ν := by
    rw [integral_tsum_of_summable_integral_norm (F:=fun (i : ↑(key ⁻¹' {b})) x => ‖F i x‖)
      (fun i => (h i).norm) (by simp only [norm_norm]; exact s.subtype _)]
    refine integral_mono (one b).1.norm ?_ fun x => norm_tsum_le_tsum_norm ((a x).summable.norm.subtype _)
    exact (exchange (F:=fun (i : ↑(key ⁻¹' {b})) x => (‖F i x‖:ℝ))
      (fun i => (h i).norm) (by simp only [norm_norm]; exact s.subtype _)
      (fun x => ((a x).summable.norm.subtype _).hasSum)).1
  have u := Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) le abs.summable
  refine ⟨fun b => (one b).1,e,?_,u,(u.tsum_le_tsum le abs.summable).trans_eq abs.tsum_eq⟩
  change HasSum (fun b => ∫ x, block b x ∂ν) _
  simp_rw [e]
  exact (exchange h s a).2.tsum_fiberwise key

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.regroup
