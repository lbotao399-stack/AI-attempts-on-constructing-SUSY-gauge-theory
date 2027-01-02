import ExactContacts.ContactRead

/-!
# Uniform support and degree bounds for the discrepancy at dimension seven
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {P : Raw}

theorem defect_class (hn : 4 ≤ n) (ha : 0 < a) (x : Site n) (z : ℂ)
    (q : P ∈ rawDim d) (g : 14 ≤ d) :
    OnCurves d (defect a x P z) ∧
    Supported (region x (d/2+2)) (defect a x P z) := by
  have c : crossedField 0 1 1 0 ∈ rawDim 14 := (crossed_dim _ _ _ _).1
  constructor
  · intro D V h u
    have b := (raw_section h u a x c).up h g
    have v := (four_section h u x).up h (show 8 ≤ d by omega)
    have t := raw_section h u a x q
    simp_rw [read_formula hn ha]
    apply Section.sub _ (Section.const h _ _)
    apply Section.sub _ t
    apply Section.sub b
    simp_rw [mul_comm _ (chargeSpin 1 0),div_eq_inv_mul]
    exact ((Section.const h _ _ |>.sub (v.scale _)).scale _).scale _
  intro U V e
  have y := raw_support a x c (show 14/2+2 ≤ d/2+2 by omega) U V e
  have u := raw_support a x q le_rfl U V e
  dsimp only at y u
  rw [read_formula hn ha,read_formula hn ha,y,u,Agree.face e (by omega)]

theorem defect_control (hn : 4 ≤ n) (ha : 0 < a) (x : Site n) (z : ℂ)
    (q : P ∈ rawDim d) :
    OnCurves (max 14 d) (defect a x P z) ∧
    Supported (region x (max 14 d/2+2)) (defect a x P z) := by
  apply defect_class hn ha _ _ _ (le_max_left _ _)
  refine Submodule.span_mono ?_ q
  rintro Q ⟨l,u,p,rfl⟩
  exact ⟨l,u,p.trans (le_max_right _ _),rfl⟩

end ExactContacts.Fluctuation
