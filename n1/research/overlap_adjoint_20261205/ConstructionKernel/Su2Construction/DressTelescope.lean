import Su2Construction.DressBound

/-! A telescoping identity in the noncommutative algebra. Replacement
starts at the first row. No assumption on the parity of the word. -/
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

variable {n k : ℕ} [NeZero n]
variable {c : r.gaugeConfig → ℂ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
  {C : ℝ} {L : Fin k → ℝ}


theorem dressed_cons {f : r.gaugeConfig → Fin (k+1) → r.slots → ℂ}
    (A : r.gaugeConfig → Op r.geometry.n) :
    dressed r c f A = (fun U => gen (f U 0 ᵥ* A U)) *
      dressed r c (fun U (j : Fin k) => f U j.succ) A := by
  funext U
  simp only [dressed,insertion,Pi.mul_apply,blade,ExteriorAlgebra.ιMulti_apply,List.ofFn_succ,
    List.prod_cons,gen,mul_smul_comm]

theorem WordBounds.tail {f : r.gaugeConfig → Fin (k+1) → r.slots → ℂ}
    {L : Fin (k+1) → ℝ} (w : WordBounds r c f C L) :
    WordBounds r c (fun U (j : Fin k) => f U j.succ) C (fun j => L j.succ) :=
  ⟨w.coeff,measurable_pi_iff.mpr (fun j => measurable_pi_iff.mp w.rows j.succ),
    w.scalar,fun j => w.lengths j.succ,w.bounded,fun U hu j => w.sized U hu j.succ⟩

theorem WordBounds.difference (w : WordBounds r c f C L)
    {A B : r.gaugeConfig → Op r.geometry.n} {a b : ℝ}
    (ha : MatrixBound r A a) (hb : MatrixBound r B b) (he : MatrixBound r (A-B) (b-a)) :
    Presentation r μ (dressed r c f A - dressed r c f B)
      (C * (Real.sqrt μ⁻¹)^k * (∏ j, L j) * (b^k - a^k)) := by
  induction k with
  | zero =>
    have h : dressed r c f A = dressed r c f B := by
      funext U
      simp [dressed,insertion,blade,ExteriorAlgebra.ιMulti_apply]
    simp only [h,sub_self,pow_zero,mul_zero]
    exact Presentation.zero
  | succ k ih =>
    have ht := (w.tail.dress (μ:=μ) ha)
    have he₀ := he.letter (μ:=μ) (fun U => f U 0) (measurable_pi_iff.mp w.rows 0)
      (w.lengths 0) (fun U hu => w.sized U hu 0)
    have hb₀ := hb.letter (μ:=μ) (fun U => f U 0) (measurable_pi_iff.mp w.rows 0)
      (w.lengths 0) (fun U hu => w.sized U hu 0)
    have hh := (he₀.mul ht).add (hb₀.mul (ih w.tail))
    convert hh using 1
    · rw [dressed_cons A,dressed_cons B]
      have hd : (fun U => gen (f U 0 ᵥ* (A-B) U)) =
          (fun U => gen (f U 0 ᵥ* A U)) - (fun U => gen (f U 0 ᵥ* B U)) := by
        funext U
        simp only [Pi.sub_apply,Matrix.vecMul_sub,gen,map_sub]
      rw [hd,sub_mul,mul_sub]
      abel
    · rw [Fin.prod_univ_succ,pow_succ,pow_succ,pow_succ]
      ring

theorem dress_error (w : WordBounds r c f C L) (μ : ℝ) (d : ℕ) :
    Presentation r μ (dressed r c f overlap - dressed r c f (partialOverlap d))
      (C * (Real.sqrt μ⁻¹)^k * (∏ j, L j) * ((1+256*(1023/1024:ℝ)^d)^k - 1)) := by
  have ht := tail_bound r d
  have hh := w.difference (μ:=μ) (overlap_bound r) (partial_bound r d)
    (by rw [add_sub_cancel_left]; exact ht)
  simpa only [one_pow] using hh

end XuGap.Su2Construction
end
