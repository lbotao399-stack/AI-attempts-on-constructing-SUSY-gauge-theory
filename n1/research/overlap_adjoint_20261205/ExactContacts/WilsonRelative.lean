import ExactContacts.BoundedShift

/-!
# Relative error of the two complex integrals after removing the same exponential
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {ε : ℝ} {z a b : ℂ}

theorem near_unit (d : ε ≤ 1/2) (u : ‖a-1‖ ≤ ε) :
    1/2 ≤ ‖a‖ ∧ a ≠ 0 := by
  have w := norm_sub_norm_le (1:ℂ) a
  rw [norm_one,norm_sub_rev] at w
  have h : 1/2 ≤ ‖a‖ := by linarith
  exact ⟨h,norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h)⟩

theorem near_ratio (d : ε ≤ 1/2) (u : ‖a-1‖ ≤ ε) (v : ‖b-1‖ ≤ ε) :
    a ≠ 0 ∧ b ≠ 0 ∧ ‖a/b-1‖ ≤ 4*ε := by
  obtain ⟨j,k⟩ := near_unit d v
  refine ⟨(near_unit d u).2,k,?_⟩
  rw [div_sub_one k,norm_div,div_le_iff₀ (norm_pos_iff.mpr k)]
  have h := norm_sub_le_norm_sub_add_norm_sub a 1 b
  rw [norm_sub_rev 1 b] at h
  linarith only [h,u,v,mul_le_mul_of_nonneg_left j ((norm_nonneg _).trans u)]

theorem relative_wilson (p : 0 < β) (k : ‖z‖ ≤ β/2) (q : 0 < C)
    (w : l.warmCost β C) (e : 0 ≤ ε)
    (r : 2*Real.log C*(‖z‖ * (n:ℝ)^4) ≤ β*Real.log (1+ε)) :
    ‖l.wilson β z / ↑(l.Z β) - 1‖ ≤ ε := by
  have d : 0 < l.Z β := l.positive _ p.le
  rw [div_sub_one (Complex.ofReal_ne_zero.mpr d.ne'),norm_div,
    Complex.norm_of_nonneg d.le,div_le_iff₀ d]
  exact (l.wilson_move p k q w r).trans_eq (by rw [Real.exp_log (by positivity)];ring)

theorem complex_ratio {A : Bool} (s : TiltLaw n A)
    (p : 0 < β) (k : ‖z‖ ≤ β/2) (q : 0 < C)
    (u : l.warmCost β C) (v : s.warmCost β C) (e : 0 ≤ ε) (d : ε ≤ 1/2)
    (r : 2*Real.log C*(‖z‖ * (n:ℝ)^4) ≤ β*Real.log (1+ε)) :
    l.wilson β z ≠ 0 ∧ s.wilson β z ≠ 0 ∧
    ‖(l.wilson β z / ↑(l.Z β)) / (s.wilson β z / ↑(s.Z β)) - 1‖ ≤ 4*ε := by
  obtain ⟨a,b,c⟩ := near_ratio d (l.relative_wilson p k q u e r) (s.relative_wilson p k q v e r)
  exact ⟨fun h => a (by rw [h,zero_div]),fun h => b (by rw [h,zero_div]),c⟩

end TiltLaw

end ExactContacts.Curvature
