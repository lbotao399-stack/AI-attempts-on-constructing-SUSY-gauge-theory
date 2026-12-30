import PairedWords.FinalRow

/-! Strong measurability of the retained row follows from the data at each step. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
variable {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)]
variable {M ε : ℝ} {t N : ℕ} {u : ℕ → ℕ → ℝ}
variable {Ω : Type}
variable [MeasurableSpace Ω] {ν : Measure Ω}

theorem compose_measurable {X Y Z : Type}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ Z]
    {A : Ω → X →L[ℂ] Y} {B : Ω → Y →L[ℂ] Z}
    (hb : AEStronglyMeasurable B ν) (ha : AEStronglyMeasurable A ν) :
    AEStronglyMeasurable (fun w => (B w).comp (A w)) ν := by
  have hc : Continuous (fun q : (Y →L[ℂ] Z) × (X →L[ℂ] Y) => q.1.comp q.2) :=
    continuous_fst.clm_comp continuous_snd
  exact hc.comp_aestronglyMeasurable (hb.prodMk ha)

theorem descend_measurable {T : Ω → Substitutions E}
    (hT : ∀ j < t, AEStronglyMeasurable (fun w => T w j) ν) :
    AEStronglyMeasurable (fun w => descend (T w) t) ν := by
  induction t with
  | zero => exact aestronglyMeasurable_const
  | succ j ih =>
    simp only [descend]
    exact compose_measurable (ih fun k hk => hT k (by omega)) (hT j (by omega))

theorem row_measurable {T : Ω → Substitutions E}
    {B : Ω → Column (E t)} {V : Ω → E 0 →L[ℂ] ℂ}
    (hT : ∀ j < t, AEStronglyMeasurable (fun w => T w j) ν)
    (hb : AEStronglyMeasurable B ν) (hv : AEStronglyMeasurable V ν) :
    AEStronglyMeasurable (fun w => atRetained (T w) (V w) (B w)) ν :=
  compose_measurable hv (compose_measurable (descend_measurable hT) hb)

#print axioms PairedWords.compose_measurable
#print axioms PairedWords.descend_measurable
#print axioms PairedWords.row_measurable

end PairedWords
end
