import ChargeLimit.JointLaw.Predictor

/-! On the support the auxiliary gate is identically one. Pass the pointwise inequality directly through the physical measure. -/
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
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}

lemma support_mono (β : ℝ) (hc : IsCutoff c) {f g : GaugeField (N*2) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U, wilsonWeight β c U ≠ 0 → f U ≤ g U) : mean β c f ≤ mean β c g := by
  refine div_le_div_of_nonneg_right
    (integral_mono (Plaquettes.integrable β hc hf) (Plaquettes.integrable β hc hg) ?_)
    (Minor.comparison N β hc).1.le
  intro U
  by_cases hw : wilsonWeight β c U = 0
  · simp [Contact.density,hw]
  exact mul_le_mul_of_nonneg_right (h U hw) (Contact.density_nonneg hc _)

lemma Predictor.compare (P : Predictor p) (β t : ℝ) (hc : IsCutoff c)
    (y : Paper.Lattice (N*2)) :
    3*t - 4*width β t * mean β c (observe P.error y) ≤ mean β c (probe (P.test β t) y) := by
  have he := observe_cont P.error_cont y
  rw [← Plaquettes.affine β hc he]
  refine support_mono β hc (continuous_const.sub (continuous_const.mul he))
    (probe_cont (P.continuous _ _) (P.nonnegative _ _) _) fun U hu => ?_
  exact P.cost β t (X:=starAt y U) (wilson_small hc hu _ _ _ p.property.ne)

structure Expense (c : SU2 → ℝ) where
  threshold : ℝ
  large : 1 ≤ threshold
  value : ℝ
  pos : 0 < value
  bound : ∀ {N : ℕ+} {β t : ℝ}, 2 ≤ N.val → threshold ≤ β → 0 ≤ t →
    ∀ {p : Face} (P : Predictor p) (y : Paper.Lattice (N*2)),
      3*t - 4*width β t * mean β c (observe P.error y) ≤ value + 12 * Real.log β / count N

end ChargeLimit.JointLaw
