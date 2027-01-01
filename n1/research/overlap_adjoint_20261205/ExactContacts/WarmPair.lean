import ExactContacts.WarmVacuum
import ExactContacts.PairShell

/-!
# Exponential and ordinary moments on the unmodified saturated law
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

open scoped ComplexOrder

theorem pair_moment :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P : Programme} {X : Auxiliary P} {f g : GoT.Test},
    Marked.Profiles X.d f g → f ≠ 0 → g ≠ 0 →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
      (∫ U, Real.exp (perSite true (P.tr.β i N) U) * (density X i N f g U).re
        ∂linkMeasure (X.size N)) ≤ C * Marked.total X i N f g := by
  obtain ⟨c,h,t⟩ := pair_floor
  refine ⟨2*max 1 (2*upperCost/c),
    one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left _ _),?_⟩
  intro P X f g u v w
  filter_upwards [t u v w, ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).comp (volume_tends X)).eventually
      (eventually_ge_atTop (2 * ‖folded X.d f‖ * ‖folded X.d g‖))] with N j r
  intro i b k
  apply paid_moment true (Complex.continuous_re.comp (density_continuous X i N f g))
    (fun U => (Complex.nonneg_iff.mp (density_nonnegative i N u U)).1) h
    (by norm_num : (1:ℝ) ≤ 2) (P.tr.β_nonneg i N) k
  · exact fun U => (density_bare u i N b U).trans
      (mul_le_mul_of_nonneg_right r (bare_nonneg _ _ _))
  rw [scale,mul_right_comm]
  exact j i b k

attribute [local instance] linkProb

theorem exp_perSite_int (P : Bool) (β : ℝ) {F : Config n → ℝ} (u : Continuous F) :
    Integrable (fun U => Real.exp (perSite P β U)*F U) (linkMeasure n) :=
  ((perSite_continuous _ _).rexp.mul u).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem every_order (P : Bool) (g : 0 ≤ β) {F : Config n → ℝ} (u : Continuous F)
    (w : ∀ U, 0 ≤ F U) {A : ℝ}
    (h : (∫ U, Real.exp (perSite P β U) * F U ∂linkMeasure n) ≤ A) (k : ℕ) :
    (∫ U, perSite P β U ^ k * F U ∂linkMeasure n) ≤ (k.factorial:ℝ)*A := by
  have t := exp_perSite_int P β u
  apply (integral_mono_of_nonneg (.of_forall (fun U =>
    mul_nonneg (pow_nonneg (perSite_nonneg P g U) k) (w U)))
    (t.const_mul (k.factorial:ℝ)) ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  refine .of_forall fun U => ?_
  have a := (div_le_iff₀' (by exact_mod_cast Nat.factorial_pos k :
    (0:ℝ) < k.factorial)).mp (Real.pow_div_factorial_le_exp _ (perSite_nonneg P g U) k)
  exact (mul_le_mul_of_nonneg_right a (w U)).trans_eq (mul_assoc _ _ _)

end ExactContacts.Curvature
