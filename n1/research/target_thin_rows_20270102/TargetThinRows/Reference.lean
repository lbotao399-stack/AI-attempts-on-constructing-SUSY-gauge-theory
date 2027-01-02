import TargetThinRows.Tower

/-! The cap on the reference envelope follows from three fixed-level bounds. This includes a trivial coordinate space. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]
    {t : Chain E A} {r : t.Rates} {q : r.Schedule}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ} {T : Experiment X.R E}

theorem reference_cap (g : t.Columns) {d y B : ℝ}
    (hd : g.d 0 ≤ d) (hy : g.y 0 ≤ y) (hb : g.C 0 ≤ B) :
    g.schedule.envelope 0 ≤ (1+d) * y * B := by
  have n : ‖(t.ascend 0).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hd0 := g.dpos 0
  have hy0 := g.first
  have hb0 := g.one 0
  have hd' := hd0.trans hd
  have hy' := zero_le_one.trans (hy0.trans hy)
  have b : g.y 0 ^ ((1:ℝ)/20) ≤ y :=
    (Real.rpow_le_self_of_one_le hy0 (by norm_num)).trans hy
  have f : g.rates.fixed 0 ≤ 1+d := by
    change ‖(t.ascend 0).toContinuousLinearMap‖ * (1+g.d 0) ≤ _
    exact (mul_le_of_le_one_left (by positivity) n).trans (by gcongr)
  apply mul_le_mul _ hb (zero_le_one.trans hb0) (by positivity)
  exact mul_le_mul f b (g.schedule.positive _).le (by positivity)

end
end TargetThinRows

#print axioms TargetThinRows.reference_cap
