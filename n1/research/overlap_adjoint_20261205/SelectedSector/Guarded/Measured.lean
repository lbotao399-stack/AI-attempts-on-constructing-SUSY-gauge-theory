import Guarded.Fibers

/-! Measurability holds on the selected chart. The obstruction test depends on the recorded supports, and the two profiles depend on the original common field. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

variable {T J Seed Ω : Type}
    (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    (inner rare : J → Ω → ℝ) (x : Ω)
    (hi : ∀ j, inner j x ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ j, rare j x ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j, rare j x ≠ 0 → inner j x = 1)
variable [DecidableEq J] [MeasurableSpace Ω]
    (mi : ∀ j, Measurable (inner j)) (mr : ∀ j, Measurable (rare j))

omit [DecidableEq J] in
include mi mr in
theorem branch_measurable (p : Record T J) (b : branches p) :
    Measurable (fun x => branch blocked p inner rare x b) := by
  have id : Measurable (fun x => profile p inner x) :=
    Finset.measurable_prod _ fun _ _ => mi _
  have z (i : Fin p.guards.length) : Measurable (fun x => telescopeAt p rare x i) :=
    (measurable_const.sub (mr _)).mul (Finset.measurable_prod _ fun _ _ => mr _)
  by_cases h : remote blocked p
  · rcases b with _|(_|i) <;> simp only [branch,if_pos h]
    · exact measurable_const
    · exact id
    · exact (measurable_const.sub id).mul (z i)
  · simp only [branch,if_neg h]
    exact measurable_const

omit [DecidableEq J] in
include mi mr in
theorem weight_measurable (b : picks g) :
    Measurable (fun x => weight blocked g inner rare x b) :=
  Finset.measurable_prod _ fun _ _ => branch_measurable blocked inner rare mi mr _ _

include mi mr in
theorem mass_measurable (old U : Finset J) :
    Measurable (fun x => mass blocked g inner rare x old U) :=
  Finset.measurable_sum _ fun _ _ => weight_measurable blocked g inner rare mi mr _

omit [DecidableEq J] in
include mi mr in
theorem part_measurable (v : Ω → ℂ) (mv : Measurable v) (b : picks g) :
    Measurable (fun x => part blocked g inner rare x (v x) b) :=
  (weight_measurable blocked g inner rare mi mr b).smul mv

end
end XuGap.Guarded
#print axioms XuGap.Guarded.branch_measurable
#print axioms XuGap.Guarded.weight_measurable
#print axioms XuGap.Guarded.mass_measurable
#print axioms XuGap.Guarded.part_measurable
