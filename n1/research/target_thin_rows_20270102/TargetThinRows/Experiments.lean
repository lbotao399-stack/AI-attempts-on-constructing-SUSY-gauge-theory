import TargetThinRows.Pass

/-! The period is fixed before the constants are chosen. All experiment indices use the same tower, including its lifting operators. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}
variable {T : I → Experiment X.R E} {S : ℕ × ℕ → Tower E ν} {B : ℝ}

def tested (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (T : I → Experiment X.R E) (S : ℕ × ℕ → Tower E ν) : Prop :=
  ∀ i, ∀ᶠ u in atTop, ∃ a : Costs, ∀ᶠ v in atTop,
    (S (u,v)).priced X c β (ψ u) (φ v) (T i) a

theorem actual_rows (hc : IsCutoff c) (hb : 0 ≤ B) (h : tested X c β φ ψ T S) :
    onRows X c β φ ψ T (fun k => (S k).lift) (fun k => (S k).upper) B := by
  intro i
  filter_upwards [h i] with u hu
  obtain ⟨a,ha⟩ := hu
  let K := 2 * (1+B)^ν
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨J,hJ,bound⟩ := uniform_exists (C := a.D) (P := a.Q) a.sep a.bound hk 1
  refine ⟨level ν K a.C (ν*J),a.b+a.P,a.d,le_max_of_le_right (by positivity),a.drop,?_⟩
  filter_upwards [ha] with v hv
  intro x hx
  obtain ⟨-,w,eq,hw⟩ := hx
  exact Tower.pass hc hk bound hv eq hw

theorem ladder_error {Ω : Type} {l : Filter Ω} {R : Ω → Tower E ν}
    (grow : Tendsto (fun k => (R k).ratio) l atTop) (i : Fin ν) :
    Tendsto (fun k => (R k).ground i - (R k).upper i) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have g := (tendsto_rpow_neg_atTop (show (0:ℝ) < 9/10 by norm_num)).comp grow
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (R k).approx i)
    (by simpa only [Function.comp_def,neg_div] using g)

end
end TargetThinRows

#print axioms TargetThinRows.tested
#print axioms TargetThinRows.actual_rows
#print axioms TargetThinRows.ladder_error
