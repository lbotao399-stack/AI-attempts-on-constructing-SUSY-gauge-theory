import Su2Exchange.Surgery

/-! Geometric expansion of the positive lifted Pfaffian without a principal logarithm on field space. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

def stepSize : ℝ := 1/40000

def contraction : ℝ := 1 - 1/1600000000

def residual (A : Matrix I I ℂ) := (1:Matrix I I ℂ) - (stepSize:ℂ) • A

theorem contraction_bounds : 0 < contraction ∧ contraction < 1 := by
  norm_num [contraction]

theorem defect_energy (A : Matrix I I ℂ) (v : Test I) :
    len (residual A *ᵥ v)^2 = len v^2 - 2 * stepSize * form A v +
      stepSize^2 * len (A *ᵥ v)^2 := by
  rw [← form_gram,residual,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,sub_mul,one_mul,
    mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul,
    form_sub,form_sub,form_one,form_scale,form_sub,form_scale,form_scale,form_scale,
    form_gram,← Matrix.star_eq_conjTranspose,form_adjoint]
  ring

theorem lift_contraction (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hm' : m ≤ 1) :
    ‖residual (Fine.lifted U m)‖ ≤ 1 - 1/800000000 := by
  apply op_bound _ (by norm_num)
  intro v
  have hx := Scalar.lift_size h hm
  rw [max_eq_left hm'] at hx
  have hy := (column_bound (Fine.lifted U m) v).trans
    (mul_le_mul_of_nonneg_right hx (len_nonneg _))
  have hv := pow_le_pow_left₀ (len_nonneg _) hy 2
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (len_nonneg _))
  rw [defect_energy,stepSize]
  linarith only [hv,accretive h hm v,sq_nonneg (len v)]

theorem tilted_contraction (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hm' : m ≤ 1) {M : ℝ} (hM : m ≤ M) (hd : Room d M)
    {f : Site (n*3) → ℝ} (hf : Slope (2*d.rate) f) :
    ‖Weighted.weight (slots f) (slots f) (residual (Fine.lifted U m))‖ ≤ contraction := by
  have ha := lifted_change h hm hM (show 0 ≤ 2*d.rate by linarith [d.rate_pos]) hd.tilt hf
  have hx := add_norm (Weighted.weight (slots f) (slots f) (residual (Fine.lifted U m)))
    (residual (Fine.lifted U m))
  apply hx.trans
  rw [residual,map_sub,Weighted.identity,map_smul,sub_sub_sub_cancel_left,← smul_sub,
    norm_smul,Complex.norm_of_nonneg (show 0 ≤ stepSize by norm_num [stepSize]),norm_sub_rev]
  have hh := lift_contraction h hm hm'
  unfold residual at hh
  unfold stepSize contraction at *
  linarith

end XuGap.Su2Construction.Exchange
end

/-! A diagonal decomposition of the log modulus with the exact factor one half for the Pfaffian. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

variable {A B : Op n}

def diagonalTerm (A : Op n) (i : Slot n) (k : ℕ) :=
  ((A^(k+1)) i i) / (k+1 : ℂ)

def slotLog (A : Op n) (i : Slot n) : ℝ :=
  (-Real.log stepSize - (∑' k, diagonalTerm (residual A) i k).re) / 2

theorem next_power (h : ‖A‖ ≤ contraction) (k : ℕ) : ‖A^k‖ ≤ contraction^k :=
  (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h k)

omit [NeZero n] in
theorem denominator_norm (k : ℕ) : ‖(k:ℂ)+1‖ = (k:ℝ)+1 := by
  rw [← Complex.ofReal_natCast k,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_of_nonneg (by positivity)]

theorem diagonal_summable (h : ‖A‖ ≤ contraction) (i : Slot n) :
    Summable (diagonalTerm A i) := by
  apply Summable.of_norm_bounded _
    (summable_geometric_of_lt_one contraction_bounds.1.le contraction_bounds.2)
  intro k
  rw [diagonalTerm,norm_div,denominator_norm]
  apply (div_le_self (norm_nonneg _) (by simp)).trans
  apply ((entry_bound _ _ _).trans (next_power h (k+1))).trans
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg contraction_bounds.1.le _) contraction_bounds.2.le

theorem trace_diagonal (h : ‖A‖ ≤ contraction) :
    Scalar.series A 1 = ∑ i, ∑' k, diagonalTerm A i k := by
  rw [← Summable.tsum_finsetSum (f:=diagonalTerm A) (s:=univ) (fun i _ => diagonal_summable h i)]
  apply tsum_congr
  intro k
  rw [Scalar.logTerm,one_pow,one_div,Matrix.trace,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [diagonalTerm,div_eq_mul_inv,mul_comm]
  rfl

theorem logarithm (h : ‖residual A‖ ≤ contraction) :
    2 * (∑ i, slotLog A i) = Real.log ‖A.det‖ := by
  have hx := congrArg (fun z : ℂ => Real.log ‖z‖)
    (Scalar.det_series (residual A) (h.trans_lt contraction_bounds.2))
  have hu : A.det ≠ 0 := by
    have he := Scalar.det_series (residual A) (h.trans_lt contraction_bounds.2)
    rw [residual,sub_sub_cancel,Matrix.det_smul] at he
    intro hz
    rw [hz,mul_zero] at he
    exact Complex.exp_ne_zero _ he
  have hp : 0 < stepSize := by norm_num [stepSize]
  simp only [Complex.norm_exp,Real.log_exp,Complex.neg_re,trace_diagonal h,
    Complex.re_sum] at hx
  rw [residual,sub_sub_cancel,Matrix.det_smul,norm_mul,norm_pow,
    Complex.norm_of_nonneg hp.le,Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hu),
    Real.log_pow] at hx
  unfold slotLog residual
  rw [← sum_div,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith only [hx]

end XuGap.Su2Construction.Exchange
end

/-! The factor from telescoping the power cancels the denominator in each logarithmic term. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

variable {A B : Op n}

theorem power_oscillation (f g : Slot n → ℝ)
    (ha : ‖Weighted.weight f f A‖ ≤ contraction)
    (hb : ‖Weighted.weight g g B‖ ≤ contraction) (k : ℕ) :
    ‖Weighted.weight f g (A^(k+1) - B^(k+1))‖ ≤
      (k+1:ℝ) * contraction^k * ‖Weighted.weight f g (A-B)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' A (k+1),pow_succ' B (k+1)]
    apply (change_product_norm f f g g A B _ _).trans
    rw [Weighted.power]
    apply (add_le_add (mul_le_mul ha ih (norm_nonneg _) contraction_bounds.1.le)
      (mul_le_mul_of_nonneg_left (next_power hb (k+1)) (norm_nonneg _))).trans_eq
    push_cast
    ring

theorem diagonal_oscillation (i : Slot n) (f g : Slot n → ℝ) (he : f i = g i)
    (ha : ‖Weighted.weight f f A‖ ≤ contraction)
    (hb : ‖Weighted.weight g g B‖ ≤ contraction) (k : ℕ) :
    ‖diagonalTerm A i k - diagonalTerm B i k‖ ≤
      contraction^k * ‖Weighted.weight f g (A-B)‖ := by
  have h := (entry_bound _ i i).trans (power_oscillation f g ha hb k)
  rw [Weighted.entry,he,sub_self,Real.exp_zero,Complex.ofReal_one,one_mul,Matrix.sub_apply] at h
  rw [diagonalTerm,diagonalTerm,← sub_div,norm_div,denominator_norm,div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

theorem slot_oscillation (i : Slot n) (f g : Slot n → ℝ) (he : f i = g i)
    (ha : ‖Weighted.weight f f (residual A)‖ ≤ contraction)
    (hb : ‖Weighted.weight g g (residual B)‖ ≤ contraction)
    (hA : ‖residual A‖ ≤ contraction) (hB : ‖residual B‖ ≤ contraction) :
    |slotLog A i - slotLog B i| ≤ 20000 * ‖Weighted.weight f g (A-B)‖ := by
  let Z := ‖Weighted.weight f g (residual A - residual B)‖
  have hs := summable_geometric_of_lt_one contraction_bounds.1.le contraction_bounds.2
  have hbnd := (norm_tsum_le_tsum_norm ((diagonal_summable hA i).sub
    (diagonal_summable hB i)).norm).trans
      (Summable.tsum_le_tsum (diagonal_oscillation i f g he ha hb)
        ((diagonal_summable hA i).sub (diagonal_summable hB i)).norm (hs.mul_right Z))
  rw [(diagonal_summable hA i).tsum_sub (diagonal_summable hB i),tsum_mul_right,
    tsum_geometric_of_lt_one contraction_bounds.1.le contraction_bounds.2] at hbnd
  have h := (Complex.abs_re_le_norm _).trans hbnd
  rw [Complex.sub_re] at h
  have hz : Z = stepSize * ‖Weighted.weight f g (A-B)‖ := by
    unfold Z residual
    rw [sub_sub_sub_cancel_left,← smul_sub,map_smul,norm_smul,
      Complex.norm_of_nonneg (show 0 ≤ stepSize by norm_num [stepSize]),map_sub,norm_sub_rev,map_sub]
  unfold Z at hz
  rw [hz] at h
  unfold contraction stepSize at h
  unfold slotLog
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

end XuGap.Su2Construction.Exchange
end
