import Su2Construction.SmearData
import Su2Construction.TimeAction
import Su2Construction.InvariantAlgebra

/-! An even number of complete temporal windings is exactly neutral
on the full algebra, before applying the expectation. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

theorem time_twice (r : FixedRegulator) (P : SourcePolynomial r) :
    timeShift r ((2*r.geometry.n:ℕ):ℤ) P = P := by
  rw [two_mul,Nat.cast_add,← time_add]
  funext U
  simp only [timeShift,moveSource,time_cfg_period]
  let R := (timeMove (n:=r.geometry.n) (r.geometry.n:ℤ)).row
  have h : ∀ v, R v = -v := time_row_period
  suffices he : ∀ p, ExteriorAlgebra.map R (ExteriorAlgebra.map R p) = p from he _
  intro p
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι v => simp only [ExteriorAlgebra.map_apply_ι,h,neg_neg]
  | mul _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]

theorem time_many (r : FixedRegulator) (P : SourcePolynomial r) (s : ℤ) :
    timeShift r (((2*r.geometry.n:ℕ):ℤ) * s) P = P := by
  let a : ℤ := ((2*r.geometry.n:ℕ):ℤ)
  have h : timeShift r a P = P := time_twice r P
  have hn : timeShift r (-a) P = P := by
    have hh := congrArg (timeShift r (-a)) h
    rw [time_add,neg_add_cancel,time_zero] at hh
    exact hh.symm
  change timeShift r (a*s) P = P
  induction s using Int.induction_on with
  | hz => rw [mul_zero,time_zero]
  | hp i ih => rw [mul_add,mul_one,← time_add,h,ih]
  | hn i ih => rw [mul_sub,mul_one,sub_eq_add_neg,← time_add,hn,ih]

theorem time_residue (r : FixedRegulator) (P : SourcePolynomial r) (s : ℤ) :
    timeShift r (cls (2*r.geometry.n) s).val P = timeShift r s P := by
  rw [cls_value,Int.emod_def,sub_eq_add_neg,← mul_neg,← time_add,time_many]

theorem word_residue (r : FixedRegulator) (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ) :
    timeWord r F (fun j => (windClass r.geometry.n t j).val) = timeWord r F t := by
  simp only [timeWord,windClass,time_residue]

theorem time_word_bound (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ)
    (h : ∀ j, finiteTest r μ (F j)) :
    finiteTest r μ (timeWord r F t) ∧
      testNorm r μ (timeWord r F t) ≤ ∏ j, testNorm r μ (F j) := by
  induction k with
  | zero =>
    simp only [timeWord,List.ofFn_zero,List.prod_nil,Finset.univ_eq_empty,Finset.prod_empty]
    exact ⟨⟨_,Presentation.unit _ _⟩,presentation_bounds (Presentation.unit _ _)⟩
  | succ k ih =>
    have hf := (time_preserves (t 0) (F 0) μ).mpr (h 0)
    obtain ⟨hg,hb⟩ := ih (fun j => F j.succ) (fun j => t j.succ) (fun j => h j.succ)
    rw [timeWord,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    refine ⟨hf.mul hg,(test_mul hf hg).trans ?_⟩
    rw [time_isometry]
    exact mul_le_mul_of_nonneg_left hb (test_nonneg _ _ _)

theorem reflected_unit (r : FixedRegulator) : reflected r 1 = 1 := by
  funext U
  simp only [reflected,timeShift,moveSource,mirrorSource,Pi.one_apply,AntiLift.one,map_one]

theorem reflected_word (r : FixedRegulator) (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ) :
    reflected r (timeWord r F t) =
      timeWord r (fun i => reflected r (F i.rev)) (fun i => -t i.rev) := by
  induction k with
  | zero => simp [timeWord,reflected_unit]
  | succ k ih =>
    rw [timeWord,List.ofFn_succ,List.prod_cons,reflected_mul,reflected_time]
    have he := ih (fun j => F j.succ) (fun j => t j.succ)
    unfold timeWord at *
    rw [he,List.ofFn_succ' (n:=k)]
    simp only [List.concat_eq_append,List.prod_append,List.prod_singleton,Fin.rev_castSucc,Fin.rev_last]

theorem time_word_invariant (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ)
    (h : ∀ j, invariantSource r (F j)) : invariantSource r (timeWord r F t) := by
  induction k with
  | zero =>
    intro g U _
    simp [timeWord]
  | succ k ih =>
    rw [timeWord,List.ofFn_succ,List.prod_cons]
    exact ((h 0).move (timeMove _)).mul
      (ih (fun i => F i.succ) (fun i => t i.succ) (fun i => h i.succ))

end XuGap.Su2Construction
end
