import ChargeLimit.ForceSine

/-! Uniform constants for an arbitrary article cutoff. They depend only
on the fixed smooth function, never on the period or the coupling. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open scoped ContDiff

structure Collar (c : SU2 → ℝ) where
  valid : IsCutoff c
  k : ℝ → ℝ
  smooth : ContDiff ℝ ∞ k
  eq : ∀ g, c g = k (tr g)
  C : ℝ
  large : 1 ≤ C
  value : ∀ g, c g ≤ C
  first : ∀ g, |_root_.deriv k (tr g)| ≤ C
  second : ∀ g, |_root_.deriv (_root_.deriv k) (tr g)| ≤ C

lemma compact {f : ℝ → ℝ} (h : Continuous f) :
    ∃ K : ℝ, ∀ g, |f (tr g)| ≤ K := by
  obtain ⟨K,hh⟩ := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨K,fun g => by simpa only [Real.norm_eq_abs] using hh _ (abs_le.mp (tr_bound g))⟩

variable {c : SU2 → ℝ}

theorem collar (hc : IsCutoff c) : Nonempty (Collar c) := by
  obtain ⟨k,s,h⟩ := hc.smooth
  have s' := (contDiff_infty_iff_deriv.mp s).2
  have s'' := (contDiff_infty_iff_deriv.mp s').2
  obtain ⟨A,hA⟩ := compact s.continuous
  obtain ⟨B,hB⟩ := compact s'.continuous
  obtain ⟨D,hD⟩ := compact s''.continuous
  refine ⟨hc,k,s,h,max 1 (max A (max B D)),le_max_left _ _,fun g => ?_,fun g => ?_,fun g => ?_⟩
  · rw [h]
    exact (le_of_abs_le (hA g)).trans (le_max_of_le_right (le_max_left _ _))
  · exact (hB g).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  exact (hD g).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

namespace Collar
variable (K : Collar c)

lemma pos : 0 < K.C := zero_lt_one.trans_le K.large

lemma d (t : ℝ) : HasDerivAt K.k (_root_.deriv K.k t) t :=
  ((contDiff_infty_iff_deriv.mp K.smooth).1 t).hasDerivAt

lemma dd (t : ℝ) : HasDerivAt (_root_.deriv K.k)
    (_root_.deriv (_root_.deriv K.k) t) t :=
  ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp K.smooth).2).1 t).hasDerivAt

end Collar

end ChargeLimit.Force
