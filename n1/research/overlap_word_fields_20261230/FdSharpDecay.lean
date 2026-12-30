import FdSharpWeight
import FdSharpGrowth

/-!
# Integrable time decay follows from the trace at the reflection plane
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point

def decayTime (t : ℝ) : ℝ := (1 + ‖t‖) ^ (-2 : ℝ)

theorem decay_pos (t : ℝ) : 0 ≤ decayTime t := by unfold decayTime; positivity

theorem decay_le (t : ℝ) : decayTime t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)

theorem decay_integrable : Integrable decayTime := by
  exact integrable_one_add_norm (by simp)

theorem decay_cancel (t : ℝ) (m : ℕ) :
    decayTime t * (1 + ‖t‖) ^ (m+2) = (1 + ‖t‖) ^ m := by
  rw [decayTime,Real.rpow_neg (by positivity),Real.rpow_two,pow_add]
  field_simp

theorem choose_weight (P : Finset (ℕ × ℕ)) (m : ℕ) (f : Test) (t : ℝ) :
    ∃ a : ℝ, 1 + a*t = 1 + ‖t‖ ∧ sn P ((factorTime a ^ m) f) ≤
      sn P ((factorTime 1 ^ m) f) + sn P ((factorTime (-1) ^ m) f) := by
  rw [Real.norm_eq_abs]
  rcases le_total 0 t with h|h
  · exact ⟨1,by rw [one_mul,abs_of_nonneg h],le_add_of_nonneg_right (apply_nonneg _ _)⟩
  · exact ⟨-1,by rw [neg_one_mul,abs_of_nonpos h],le_add_of_nonneg_left (apply_nonneg _ _)⟩

theorem trace_decay {A : MatrixForm T} (q : TraceZero A) {V : T.L} {N m : ℕ}
    (b : Bilateral T A V N m) :
    ∃ (C : ℝ) (S : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (t : ℝ) (f : Test) v w,
      ‖A V (tr (-clock t) f) v w‖ ≤ decayTime t * C * sn S f *
        ‖(T.U.energy N v : T.H)‖ * ‖(T.U.energy m w : T.H)‖ := by
  obtain ⟨C,S,h,j⟩ := b
  obtain ⟨D,M,P,d,g⟩ := translate_cost S
  obtain ⟨R,Q,p,k⟩ := weight_bound P (M+2)
  refine ⟨C * D * R,Q,by positivity,fun t f v w => ?_⟩
  obtain ⟨a,e,u⟩ := choose_weight P (M+2) f t
  have z := j (tr (-clock t) ((factorTime a ^ (M+2)) f)) v w
  rw [weighted_trace q,e,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at z
  have l := g ((factorTime a ^ (M+2)) f) (-clock t)
  rw [norm_neg,clock_norm] at l
  have i := l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (u.trans (k f)) d) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (1 + ‖t‖) ^ (M+2) by positivity)
  refine z.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left i h) (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_)
  rw [← decay_cancel t M]
  ring

#print axioms FieldReconstruction.decayTime
#print axioms FieldReconstruction.decay_pos
#print axioms FieldReconstruction.decay_le
#print axioms FieldReconstruction.decay_integrable
#print axioms FieldReconstruction.decay_cancel
#print axioms FieldReconstruction.choose_weight
#print axioms FieldReconstruction.trace_decay
end FieldReconstruction
