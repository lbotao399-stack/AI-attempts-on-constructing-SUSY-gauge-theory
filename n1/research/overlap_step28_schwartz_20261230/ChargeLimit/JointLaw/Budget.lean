import ChargeLimit.JointLaw.Numerator

/-! Turn a one-coordinate budget, uniform over the other five group elements, into a local conditional test. -/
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

lemma local_bound (K : Force.Collar c) (hn : 2 ≤ N.val) (hb : 1 ≤ β) (ha : 0 ≤ A)
    (hw : Continuous W) (hw' : ∀ X, 0 ≤ W X) (ht : 0 ≤ τ)
    (hm : ∀ X, average p W X ≤ τ) (y : Paper.Lattice (N*2))
    (hg : Plaquettes.numerator K N β (fun _ => τ) / Minor.fermionic N β c ≤
      Real.exp (A*count N+6*Real.log β)) :
    mean β c (probe W y) ≤ 2*A + 12 * Real.log β / count N := by
  obtain ⟨σ,i,h⟩ := align p
  have he := pad_cont p τ hw
  have hl : ∀ X, 0 ≤ pad p τ W X := fun X => (hw' _).trans (pad_ge hm X)
  have hh := (h.mean_exp K (zero_lt_one.trans_le hb) ht he hl (pad_mass p τ hw) y).trans hg
  have hv := Plaquettes.jensen β K.valid (aggregate_cont σ he hl y) hh
  rw [aggregate_mean β K.valid _ he hl] at hv
  refine le_trans ?_ (Plaquettes.divide hn ha hb hv)
  apply Plaquettes.mono β K.valid (probe_cont hw hw' y) (probe_cont he hl y)
  intro U
  exact Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (hw' _))
    (add_le_add le_rfl (pad_ge hm _))

structure Budget (c : SU2 → ℝ) (A : ℝ) where
  threshold : ℝ
  large : 1 ≤ threshold
  value : ℝ
  pos : 0 < value
  log_test : ∀ {N : ℕ+} {β r : ℝ}, 2 ≤ N.val → threshold ≤ β → 0 < r → β*r^2 = 1 →
    ∀ {p : Face} {W : Fan → ℝ}, Continuous W → (∀ X, 0 ≤ W X) → (∀ X, average p W X ≤ A*r^3) →
    ∀ y : Paper.Lattice (N*2), mean β c (probe W y) ≤ value + 12 * Real.log β / count N

end ChargeLimit.JointLaw
