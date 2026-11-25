-- SPDX-License-Identifier: Apache-2.0
import YM.TraceExtension.WilsonTrace
import YM.Extraction.Inherited
import Mathlib.MeasureTheory.Group.Measure

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace OctoberRecovery
open YM YM.Table YM.Extraction MeasureTheory Filter
open scoped BigOperators Topology ComplexOrder NNReal

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}

/-- The real reflected, smeared Gram pairing of two actual positive-time tests. -/
def reflected_read (T : Table C.book) (Q R : PastTest C.book timeAxis) : ℝ :=
  (∫ z, T.smeared timeAxis Q R z).re

/-- Two real test coefficients in the original smeared RP law. -/
private lemma real_gram (T : Table C.book) (hrp : T.RPSmear)
    (Q R : PastTest C.book timeAxis) (x z : ℝ)
    (hq : reflected_read T Q Q = x) (hqr : reflected_read T Q R = z)
    (hrq : reflected_read T R Q = z) (hx : 0 < x) :
    z^2 ≤ x * reflected_read T R R := by
  let tests : Fin 2 → PastTest C.book timeAxis := ![Q,R]
  let c : Fin 2 → ℂ := ![(z:ℂ),-(x:ℂ)]
  have law := hrp.2 timeAxis 2 tests c
  have nonneg := law.1
  simp [tests, c, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] at nonneg
  change 0 ≤ z*z*reflected_read T Q Q + -(z*x*reflected_read T Q R) +
    (-(x*z*reflected_read T R Q) + x*x*reflected_read T R R) at nonneg
  rw [hq, hqr, hrq] at nonneg
  by_contra! opposite
  have bad := mul_lt_mul_of_pos_left opposite hx
  nlinarith only [bad, nonneg]

/-- One-letters on the source's positive-time test space, with the same raw degree-four
trace of the fixed witness at each placement. -/
def trace_half (F : Spec.Final C o S) (b : Test 1)
    (hb : ∀ x ∈ tsupport (b : Points 1 → ℂ), Points.allAbove timeAxis 0 x) :
    PastTest C.book timeAxis := ⟨1,fun _ => ⟨4,S.representative 4 (TraceExtension.center F)⟩,b,hb⟩

/-- A closed radius-1/64 ball at time (j+1)/16 lies on the positive side. -/
theorem trace_support_above (j : ℕ) (b : Test 1)
    (inside : ∀ x ∈ tsupport (b : Points 1 → ℂ),
      ‖x 0 - (((j+1 : ℕ) : ℝ)/16) • basis timeAxis‖ ≤ 1/64) :
    ∀ x ∈ tsupport (b : Points 1 → ℂ), Points.allAbove timeAxis 0 x := by
  intro x hx i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have h := (PiLp.norm_apply_le (x 0 - (((j+1 : ℕ) : ℝ)/16) • basis timeAxis) timeAxis).trans (inside x hx)
  have h' : |x 0 timeAxis - ((j:ℝ)+1)/16| ≤ 1/64 := by
    simpa [Real.norm_eq_abs] using h
  linarith [(abs_le.mp h').1, Nat.cast_nonneg (α := ℝ) j]

private def trace_increment : Points 1 := points fun _ => ((1:ℝ)/16) • basis timeAxis

private theorem increment_word (v : Fin 1 → C.book.Token) (x : Points 1) :
    Word.realize v (x+trace_increment) =
      Word.carry (Word.realize v x) (((1:ℝ)/16) • basis timeAxis) := by
  simp only [Word.realize, Word.carry, List.map_ofFn]
  rfl

/-- Moving one positive-time half bump forward by one placement has the same
effect on either side of the reflected Gram form. -/
private theorem bump_gram_step (F : Spec.Final C o S) (T : Table C.book)
    (homogeneous : T.Homogeneous) (b : ℕ → Test 1)
    (past : ∀ j x, x ∈ tsupport (b j : Points 1 → ℂ) → Points.allAbove timeAxis 0 x)
    (shift : ∀ j x, b (j+1) (x+trace_increment) = b j x) (i k : ℕ) :
    let Q := fun j => trace_half F (b j) (past j)
    reflected_read T (Q (i+1)) (Q k) = reflected_read T (Q i) (Q (k+1)) := by
  intro Q
  letI pointHaar : (volume : Measure (Points 1)).IsAddHaarMeasure :=
    isAddHaarMeasure_basis_addHaar (stdOrthonormalBasis ℝ (Points 1)).toBasis
  letI pointRight : (volume : Measure (Points 1)).IsAddRightInvariant := inferInstance
  letI prodRight : ((volume : Measure (Points 1)).prod (volume : Measure (Points 1))).IsAddRightInvariant :=
    Measure.prod.instIsAddRightInvariant (μ := (volume : Measure (Points 1))) (ν := (volume : Measure (Points 1)))
  let v : Fin 1 → C.book.Token := fun _ => ⟨4,S.representative 4 (TraceExtension.center F)⟩
  let P (i k : ℕ) (z : Points 1 × Points 1) :=
    star (b i z.1) * b k z.2 * T.gram timeAxis (Word.realize v z.1) (Word.realize v z.2)
  change (∫ z, P (i+1) k z).re = (∫ z, P i (k+1) z).re
  apply congrArg Complex.re
  calc
    (∫ z, P (i+1) k z) = ∫ z, P (i+1) k (z+(trace_increment,0)) :=
      (integral_add_right_eq_self (μ := (volume : Measure (Points 1)).prod volume) (P (i+1) k) _).symm
    _ = ∫ z, P i (k+1) (z+(0,trace_increment)) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      simp only [P, Prod.fst_add, Prod.snd_add, add_zero, shift, increment_word]
      by_cases hx : b i z.1 = 0
      · simp [hx]
      by_cases hy : b k z.2 = 0
      · simp [hy]
      let X : OS.Future C.book timeAxis :=
        ⟨Word.realize v z.1, Pairing.living v (Pairing.stays (Q i) (subset_closure hx))⟩
      let Y : OS.Future C.book timeAxis :=
        ⟨Word.realize v z.2, Pairing.living v (Pairing.stays (Q k) (subset_closure hy))⟩
      exact congrArg (fun w : ℂ => star (b i z.1) * b k z.2 * w)
        (OS.sym_time homogeneous timeAxis X Y (1/16 : ℝ≥0))
    _ = ∫ z, P i (k+1) z := integral_add_right_eq_self (μ := (volume : Measure (Points 1)).prod volume) (P i (k+1)) _

/-- The pointwise matching of the three translated bumps in the written proof
identifies the real cross pairing with the midway diagonal in both orders. -/
def midway (T : Table C.book) (Q : ℕ → PastTest C.book timeAxis) : Prop :=
  ∀ j : ℕ, j < 6 →
    reflected_read T (Q j) (Q (j+2)) = reflected_read T (Q (j+1)) (Q (j+1)) ∧
    reflected_read T (Q (j+2)) (Q j) = reflected_read T (Q (j+1)) (Q (j+1))

/-- The six actual reflected Gram minors at the eight equally spaced placements. -/
theorem six_reflected_minors (T : Table C.book) (hrp : T.RPSmear)
    (Q : ℕ → PastTest C.book timeAxis) (matchTests : midway T Q)
    (positive : ∀ j : ℕ, j ≤ 7 → 0 < reflected_read T (Q j) (Q j)) :
    (reflected_read T (Q 1) (Q 1))^7 ≤
      reflected_read T (Q 7) (Q 7) * (reflected_read T (Q 0) (Q 0))^6 := by
  let A (j : ℕ) := reflected_read T (Q j) (Q j)
  have adj (j : ℕ) (hj : j < 6) : A (j+1)^2 ≤ A j * A (j+2) :=
    real_gram T hrp (Q j) (Q (j+2)) _ _ rfl
      (matchTests j hj).1 (matchTests j hj).2 (positive j (by omega))
  have ratio (j : ℕ) (hj : j < 6) : A (j+1)/A j ≤ A (j+2)/A (j+1) := by
    rw [div_le_div_iff₀ (positive j (by omega)) (positive (j+1) (by omega))]
    nlinarith only [adj j hj]
  have base (j : ℕ) (hj : j ≤ 6) : A 1 / A 0 ≤ A (j+1) / A j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (ratio j (by omega))
  have lower (j : ℕ) (hj : j ≤ 6) : A 1 ^ (j+1) ≤ A (j+1) * A 0 ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have d := (div_le_div_iff₀ (positive 0 (by decide)) (positive (j+1) (by omega))).mp
        (base (j+1) hj)
      calc
        A 1 ^ (j+1+1) = A 1 ^ (j+1) * A 1 := pow_succ ..
        _ ≤ (A (j+1) * A 0 ^ j) * A 1 :=
          mul_le_mul_of_nonneg_right (ih (by omega)) (positive 1 (by decide)).le
        _ = (A 1 * A (j+1)) * A 0 ^ j := by ring
        _ ≤ (A ((j+1)+1) * A 0) * A 0 ^ j :=
          mul_le_mul_of_nonneg_right d (pow_nonneg (positive 0 (by decide)).le _)
        _ = _ := by ring
  exact lower 6 (by decide)

/-- Literal finite Wilson reading with the reflected label on the first leg. -/
def matched_wilson_read (C : Family G) (N p : ℕ) (Q : PastTest C.book timeAxis) : ℝ :=
  (Order.smears C N p (Pairing.tied Q.v Q.v timeAxis) (Pairing.withOther Q Q)).re

private theorem matched_tendsto (F : Spec.Final C o S)
    (ordered : (Order.mk .full o.per).Ordered C S) (Q : PastTest C.book timeAxis) :
    Tendsto (fun z : ℕ × ℕ => matched_wilson_read C z.1 z.2 Q)
      (Order.mk .full o.per).fuse (𝓝 (reflected_read S Q Q)) := by
  let t := Pairing.withOther Q Q
  let v := Pairing.tied Q.v Q.v timeAxis
  have h := ordered.reads _ v t
  have reach := Order.along h
  have re := Complex.continuous_re.continuousAt.tendsto.comp reach
  change Tendsto _ _ (𝓝 (t.applyTo (fun x => S.read x v)).re) at re
  have eq := Pairing.at_integral S F.room.kernel.laws.toSymmetric F.room.kernel.smooth Q Q
  change t.applyTo (fun x => S.read x v) = _ at eq
  rw [eq] at re
  exact re

/-- Positivity hypotheses and translation matching are discharged analytically in
matched_trace_positivity.md for the radius-1/64 bump.  The adjacent minor bound and
eventual, same-row finite measurement inequality use the original mixed table. -/
theorem matched_wilson_cutoff (F : Spec.Final C o S)
    (ordered : (Order.mk .full o.per).Ordered C S) (b : ℕ → Test 1)
    (support : ∀ j : ℕ, ∀ x ∈ tsupport (b j : Points 1 → ℂ),
      ‖x 0 - (((j+1 : ℕ) : ℝ)/16) • basis timeAxis‖ ≤ 1/64)
    (shift : ∀ j x, b (j+1) (x + points (fun _ : Fin 1 => ((1:ℝ)/16) • basis timeAxis)) = b j x)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1) :
    let Q := fun j => trace_half F (b j) (trace_support_above j (b j) (support j))
    (∀ j : ℕ, j ≤ 7 → 0 < reflected_read S (Q j) (Q j)) →
    (Order.mk .full o.per).late fun N p =>
      0 < matched_wilson_read C N p (Q 0) ∧ 0 < matched_wilson_read C N p (Q 1) ∧
      0 < (1-η) * (matched_wilson_read C N p (Q 1))^7 / (matched_wilson_read C N p (Q 0))^6 ∧
      (1-η) * (matched_wilson_read C N p (Q 1))^7 / (matched_wilson_read C N p (Q 0))^6 <
        matched_wilson_read C N p (Q 7) := by
  intro Q positive
  have move := bump_gram_step F S F.room.kernel.translations b (fun j => trace_support_above j (b j) (support j)) shift
  have matchTests : midway S Q := fun j _ => ⟨(move j (j+1)).symm,move (j+1) j⟩
  let A (j : ℕ) := reflected_read S (Q j) (Q j)
  let W (j : ℕ) (z : ℕ × ℕ) := matched_wilson_read C z.1 z.2 (Q j)
  let order := Order.mk .full o.per
  have conv (j : ℕ) : Tendsto (W j) order.fuse (𝓝 (A j)) :=
    matched_tendsto F ordered (Q j)
  have p0 : 0 < A 0 := positive 0 (by decide)
  have p1 : 0 < A 1 := positive 1 (by decide)
  have bound : A 1^7 ≤ A 7 * A 0^6 := six_reflected_minors S F.room.kernel.onTests Q matchTests positive
  have strict : (1-η) * A 1^7 / A 0^6 < A 7 := by
    apply (div_lt_iff₀ (pow_pos p0 _)).2
    exact (by nlinarith only [hη, mul_pos hη (pow_pos p1 7), bound])
  have ratio := (((conv 1).pow 7).const_mul (1-η)).div ((conv 0).pow 6) (pow_ne_zero _ p0.ne')
  change ∀ᶠ z : ℕ × ℕ in order.fuse, 0 < W 0 z ∧ 0 < W 1 z ∧ 0 < (1-η)*W 1 z^7/W 0 z^6 ∧ (1-η)*W 1 z^7/W 0 z^6 < W 7 z
  filter_upwards [(conv 0).eventually (lt_mem_nhds p0),
    (conv 1).eventually (lt_mem_nhds p1), ratio.eventually_lt (conv 7) strict] with z h0 h1 hz
  exact ⟨h0,h1,div_pos (mul_pos (sub_pos.mpr hη') (pow_pos h1 _)) (pow_pos h0 _),hz⟩

end OctoberRecovery
#print axioms OctoberRecovery.trace_support_above
#print axioms OctoberRecovery.six_reflected_minors
#print axioms OctoberRecovery.matched_wilson_cutoff
