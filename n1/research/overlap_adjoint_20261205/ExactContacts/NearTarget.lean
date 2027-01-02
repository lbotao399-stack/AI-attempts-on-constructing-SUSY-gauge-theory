import ExactContacts.TrialZoom

/-!
# Reaching every nearby link with a bounded rescaled coordinate
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {B : ℝ}

theorem positive_row (u : SU2) :
    ∃ q, radiusSq q = 1 ∧ (∀ j, |q j| ≤ 1) ∧ 0 ≤ q 0 ∧ step q = u := by
  obtain ⟨q,h,w,rfl⟩ := step_surjective u
  by_cases p : 0 ≤ q 0
  · exact ⟨q,h,w,p,rfl⟩
  have e : radiusSq (-q) = 1 := by simpa [radiusSq] using h
  refine ⟨-q,e,fun i => by simpa using w i,neg_nonneg.mpr (le_of_not_ge p),?_⟩
  have a : row (-q) = -row q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [row,add_comm]
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (step (-q)) = fundamental (step q)
  rw [step_matrix _ (by rw [e];norm_num),step_matrix _ (by rw [h];norm_num),
    e,h,a,neg_mul_neg]

theorem reaches_near (b : 1 ≤ B) (p : 1 ≤ R) {u v : SU2}
    (w : ‖fundamental u - fundamental v‖ ≤ B/R) : Reaches R B u v := by
  obtain ⟨q,e,a,r,t⟩ := positive_row (u*v⁻¹)
  have h := step_chord q (by rw [e]; norm_num)
  have c : ‖(1:Mat2)-fundamental (u*v⁻¹)‖ = ‖fundamental u-fundamental v‖ := by
    rw [← show fundamental 1 = 1 from rfl,← Marked.chord_right v,one_mul,inv_mul_cancel_right,
      norm_sub_rev]
  rw [e,one_mul,t,c] at h
  have g := pow_le_pow_left₀ (norm_nonneg _) w 2
  have y := e
  rw [radiusSq,Fin.sum_univ_four] at y
  refine ⟨q,e,a,fits_near b p (le_trans (le_abs_self _) (a _)) ?_,t⟩
  intro j
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  by_cases l : j = 0
  · subst j
    rw [show home 0 = 1 from rfl]
    have s := le_trans (le_abs_self _) (a 0)
    nlinarith only [h,g,y,r,s,mul_nonneg r (sub_nonneg.mpr s),sq_nonneg (q 1),sq_nonneg (q 2),
      sq_nonneg (q 3)]
  rw [show home j = 0 from if_neg l,sub_zero]
  have m : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases m with rfl|rfl|rfl <;>
    linarith only [h,g,sq_nonneg (q 1),sq_nonneg (q 2),sq_nonneg (q 3)]

end ExactContacts.Fluctuation
