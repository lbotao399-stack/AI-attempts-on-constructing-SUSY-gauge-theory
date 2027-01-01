import ChargeLimit.JointLaw.Refresh

/-! Complete any uniform one-coordinate Haar budget to an exact mass without making the test smaller. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}

lemma average_cont (p : Face) (hw : Continuous W) : Continuous (average p W) := by
  have h : Continuous (Function.uncurry fun X : Fan =>
      fun g => W (Function.update X p g)) := hw.comp (continuous_update _)
  simpa only [MeasureTheory.setIntegral_univ] using!
    continuous_parametric_integral_of_continuous (μ:=haar) h isCompact_univ

lemma average_update (p : Face) (W : Fan → ℝ) (X : Fan) (g : SU2) :
    average p W (Function.update X p g) = average p W X := by
  simp only [average,Function.update_idem]

def pad (p : Face) (τ : ℝ) (W : Fan → ℝ) (X : Fan) :=
  W X + (τ - average p W X)

lemma pad_cont (p : Face) (τ : ℝ) (hw : Continuous W) : Continuous (pad p τ W) :=
  hw.add (continuous_const.sub (average_cont _ hw))

lemma pad_ge (h : ∀ X, average p W X ≤ τ) (X : Fan) : W X ≤ pad p τ W X :=
  le_add_of_nonneg_right (sub_nonneg.mpr (h X))

lemma pad_mass (p : Face) (τ : ℝ) (hw : Continuous W) (X : Fan) :
    average p (pad p τ W) X = τ := by
  have hi : Integrable (fun g => W (Function.update X p g)) haar :=
    (hw.comp (update_cont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [average]
  simp only [pad,average_update]
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,← average]
  ring

end ChargeLimit.JointLaw
