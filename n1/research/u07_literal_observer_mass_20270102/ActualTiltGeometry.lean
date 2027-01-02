import n1.research.u07_literal_observer_mass_20270102.ActualTiltSource
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Original physical positive sea, literal deterministic face roster and
all-row MovingActual event. Finite source binding only. -/
noncomputable section
open scoped Matrix BigOperators ENNReal
open Finset MeasureTheory
namespace U07ActualTiltSource
open XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

/-! The exact original positive-history density, written with the actual
U01 denominator and not with a postulated probability space. -/

/-- The literal original positive bare faces, with the positive orientation
built in the carrier. The roster for a site is a *deterministic* Finset. -/
abbrev PositiveFace (n : ℕ) :=
  Site n × {q : Fin 4 × Fin 4 // q.1 < q.2}

def faceDeficit (U : Config n) (p : PositiveFace n) : ℝ :=
  (2 - traceReal (plaquette U p.1 p.2.val.1 p.2.val.2))/2

def faceAmplitude (U : Config n) (z τ : ℝ) (D0 : Finset (PositiveFace n)) : ℝ :=
  Real.exp ((99/100:ℝ) * z *
    ∑ p ∈ D0, if (64*τ)^2 ≤ 2*faceDeficit U p then faceDeficit U p else 0)

theorem actual_fundamental_continuous : Continuous fundamental :=
  continuous_subtype_val.comp continuous_subtype_val

theorem actual_face_trace_continuous : Continuous traceReal := by
  unfold traceReal Matrix.trace
  fun_prop

/-- Exact finite continuity of the original spin-color hopping matrix. -/
theorem actual_adjColor_continuous (a b : Fin 3) : Continuous (fun U : SU2 => adjColor U a b) := by
  unfold adjColor
  exact continuous_const.mul (actual_face_trace_continuous.comp
    ((continuous_const.mul actual_fundamental_continuous).mul continuous_const |>.mul
      actual_fundamental_continuous.matrix_conjTranspose))

open scoped Matrix.Norms.L2Operator in
theorem actual_shift_continuous (μ : Fin 4) :
    Continuous (fun U : Config n => shift U μ) := by
  apply continuous_matrix
  intro i j
  unfold shift
  split
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((actual_adjColor_continuous i.2.2 j.2.2).comp (continuous_apply (i.1,μ))))
  · exact continuous_const

open scoped Matrix.Norms.L2Operator in
theorem actual_wilsonH_continuous :
    Continuous (fun U : Config n => wilsonH U) := by
  unfold wilsonH wilsonX wilsonLap wilsonDiff
  apply continuous_const.mul
  apply continuous_const.add
  apply continuous_finsetSum
  intro μ _
  have h := actual_shift_continuous (n:=n) μ
  have ha : Continuous (fun U : Config n =>
      (1/2:ℂ) • (shift U μ + star (shift U μ))) :=
    (h.add h.matrix_conjTranspose).const_smul (1/2:ℂ)
  have hb : Continuous (fun U : Config n =>
      (1/2:ℂ) • (shift U μ - star (shift U μ))) :=
    (h.sub h.matrix_conjTranspose).const_smul (1/2:ℂ)
  have hc : Continuous (fun U : Config n =>
      (1:Op n) - (1/2:ℂ) • (shift U μ + star (shift U μ))) :=
    continuous_const.sub ha
  have hd : Continuous (fun U : Config n =>
      liftSpin (gammaSpin μ) * ((1/2:ℂ) • (shift U μ - star (shift U μ)))) :=
    continuous_const.mul hb
  exact hc.add hd

theorem actual_signCoeff_nonneg (k : ℕ) : 0 ≤ signCoeff k := by
  induction k with
  | zero => simp [signCoeff]
  | succ k ih => rw [signCoeff]; positivity

theorem actual_signCoeff_le_one (k : ℕ) : signCoeff k ≤ 1 := by
  induction k with
  | zero => simp [signCoeff]
  | succ k ih =>
    rw [signCoeff]
    have h : ((k:ℝ)+1/2)/((k:ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_of_le_one_left (actual_signCoeff_nonneg k) h).trans ih

/- The original proof-only continuous polarity extension from
ActualU1SourceWellDefinedU01; never used as the physical matrix
at a point outside original admission with positive density. -/
open scoped Matrix.Norms.L2Operator in
def actualClippedSlack (H : Op n) : Op n :=
  Complex.ofReal ((1023/1024:ℝ) / max (1023/1024:ℝ) ‖slack H‖) • slack H

open scoped Matrix.Norms.L2Operator in
omit [NeZero n] in
theorem actualClippedSlack_continuous : Continuous (actualClippedSlack (n:=n)) := by
  have hs : Continuous (slack (n:=n)) := by
    unfold slack
    fun_prop
  have hc : Continuous (fun H : Op n => Complex.ofReal
      ((1023/1024:ℝ) / max (1023/1024:ℝ) ‖slack H‖)) := by
    apply Complex.continuous_ofReal.comp
    apply continuous_const.div (continuous_const.max hs.norm)
    intro H
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  exact hc.smul hs

open scoped Matrix.Norms.L2Operator in
omit [NeZero n] in
theorem actualClippedSlack_norm (H : Op n) :
    ‖actualClippedSlack H‖ ≤ 1023/1024 := by
  unfold actualClippedSlack
  have hpos : 0 < max (1023/1024:ℝ) ‖slack H‖ :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

open scoped Matrix.Norms.L2Operator in
omit [NeZero n] in
theorem actualClippedSlack_eq (H : Op n) (h : ‖slack H‖ ≤ 1023/1024) :
    actualClippedSlack H = slack H := by
  simp [actualClippedSlack,max_eq_left h,show (1023/1024:ℝ)≠0 by norm_num]

open scoped Matrix.Norms.L2Operator in
def actualPolarityExtension (H : Op n) : Op n :=
  ((1/16:ℂ) • H) * ∑' k : ℕ, (signCoeff k:ℂ) • (actualClippedSlack H)^k

open scoped Matrix.Norms.L2Operator in
theorem actualPolarityExtension_continuous :
    Continuous (actualPolarityExtension (n:=n)) := by
  letI : Nonempty (Slot n) := inferInstance
  have hleft : Continuous (fun H : Op n => ((1/16:ℂ) • H)) :=
    continuous_id.const_smul (1/16:ℂ)
  unfold actualPolarityExtension
  apply hleft.mul
  apply continuous_tsum (u:=fun k:ℕ => (1023/1024:ℝ)^k)
  · intro k
    exact (actualClippedSlack_continuous (n:=n) |>.pow k).const_smul (signCoeff k:ℂ)
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro k H
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (actual_signCoeff_nonneg k)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (actual_signCoeff_le_one k)).trans
      (norm_pow_le _ _)).trans (pow_le_pow_left₀ (norm_nonneg _) (actualClippedSlack_norm H) _)

def actualOverlapExtension (U : Config n) : Op n :=
  (1/2:ℂ) • (1+chir*actualPolarityExtension (wilsonH U))

open scoped Matrix.Norms.L2Operator in
theorem actualOverlapExtension_continuous :
    Continuous (actualOverlapExtension (n:=n)) := by
  have h := (actualPolarityExtension_continuous (n:=n)).comp
    (actual_wilsonH_continuous (n:=n))
  have hm : Continuous (fun U : Config n => chir * actualPolarityExtension (wilsonH U)) :=
    continuous_const.mul h
  have ha : Continuous (fun U : Config n =>
      (1:Op n) + chir * actualPolarityExtension (wilsonH U)) := continuous_const.add hm
  exact ha.const_smul (1/2:ℂ)

open scoped Matrix.Norms.L2Operator in
theorem actualOverlapExtension_eq (U : Config n)
    (h : ‖slack (wilsonH U)‖ ≤ 1023/1024) :
    actualOverlapExtension U = overlap U := by
  unfold actualOverlapExtension overlap actualPolarityExtension polarity
  rw [actualClippedSlack_eq _ h]

theorem actual_plaquette_continuous (x : Site n) (μ ν : Fin 4) :
    Continuous (fun U : Config n => plaquette U x μ ν) := by
  unfold plaquette
  have F (l : Link n) : Continuous (fun U : Config n => fundamental (U l)) :=
    actual_fundamental_continuous.comp (continuous_apply l)
  exact (((F _).mul (F _)).mul (F _).matrix_conjTranspose).mul (F _).matrix_conjTranspose

/-- The actual original smooth positive-type collar, including its
Haar convolution and physical plaquette weight. -/
theorem actual_cutoffBump_continuous : Continuous cutoffBump := by
  have he : cutoffBump = fun u => expNegInvGlue (1-(240:ℝ)^2*(2-traceReal u)) := by
    funext u
    unfold cutoffBump expNegInvGlue
    by_cases h : (240:ℝ)^2*(2-traceReal u) < 1
    · have ht : ¬1-(240:ℝ)^2*(2-traceReal u) ≤ 0 := by linarith
      simp [h,ht]
    · have ht : 1-(240:ℝ)^2*(2-traceReal u) ≤ 0 := by linarith
      simp [h,ht]
  rw [he]
  exact (expNegInvGlue.contDiff (n:=0)).continuous.comp (continuous_const.sub
    (continuous_const.mul (continuous_const.sub actual_face_trace_continuous)))

theorem actual_collar_continuous : Continuous collar := by
  have hf : Continuous (Function.uncurry (fun (u : Mat2) (v : SU2) =>
    cutoffBump (fundamental v)*cutoffBump (star u*fundamental v))) := by
    apply (actual_cutoffBump_continuous.comp (actual_fundamental_continuous.comp continuous_snd)).mul
    exact actual_cutoffBump_continuous.comp
      (continuous_fst.matrix_conjTranspose.mul (actual_fundamental_continuous.comp continuous_snd))
  have hb (u : Mat2) : 0 ≤ cutoffBump u ∧ cutoffBump u ≤ 1 := by
    unfold cutoffBump
    split
    · rename_i hp
      constructor
      · exact (Real.exp_pos _).le
      · calc
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr
            (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))
          _ = 1 := Real.exp_zero
    · norm_num
  unfold collar
  apply continuous_of_dominated (bound := fun _ : SU2 => (1:ℝ))
  · intro u
    exact (hf.comp (continuous_const.prodMk continuous_id
      : Continuous fun v : SU2 => (u,v))).aestronglyMeasurable
  · intro u
    refine Filter.Eventually.of_forall fun v => ?_
    change ‖cutoffBump (fundamental v) * cutoffBump (star u * fundamental v)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb _).1 (hb _).1)]
    simpa only [mul_one] using
      mul_le_mul (hb (fundamental v)).2 (hb (star u * fundamental v)).2
        (hb (star u * fundamental v)).1 zero_le_one
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun v =>
      hf.comp (continuous_id.prodMk continuous_const : Continuous fun u : Mat2 => (u,v))

theorem actual_gaugeDensity_continuous (β : ℝ) :
    Continuous (gaugeDensity (n:=n) β) := by
  unfold gaugeDensity
  apply continuous_finsetProd
  intro x _
  apply continuous_finsetProd
  intro μ _
  apply continuous_finsetProd
  intro ν _
  by_cases h : μ<ν
  · simp only [if_pos h,plaquetteWeight]
    exact (Real.continuous_exp.comp (continuous_const.mul
      (actual_face_trace_continuous.comp (actual_plaquette_continuous x μ ν)))).mul
      (actual_collar_continuous.comp (actual_plaquette_continuous x μ ν))
  · simp only [if_neg h]
    exact continuous_const

def actualMajoranaExtension (U : Config n) (m : ℝ) : Op n :=
  charge * ((m:ℂ) • 1 + ((1-m:ℝ):ℂ) • actualOverlapExtension U)

open scoped Matrix.Norms.L2Operator in
theorem actualMajoranaExtension_continuous (m : ℝ) :
    Continuous (fun U : Config n => actualMajoranaExtension U m) := by
  have hs : Continuous (fun U : Config n =>
      ((1-m:ℝ):ℂ) • actualOverlapExtension U) :=
    (actualOverlapExtension_continuous (n:=n)).const_smul ((1-m:ℝ):ℂ)
  have ha : Continuous (fun U : Config n =>
      (m:ℂ) • (1:Op n) + ((1-m:ℝ):ℂ) • actualOverlapExtension U) :=
    continuous_const.add hs
  exact continuous_const.mul ha

open scoped Matrix.Norms.L2Operator in
theorem actualMajoranaExtension_eq (U : Config n) (m : ℝ)
    (hg : ‖slack (wilsonH U)‖ ≤ 1023/1024) :
    actualMajoranaExtension U m = majoranaMatrix U m := by
  unfold actualMajoranaExtension majoranaMatrix massive
  rw [actualOverlapExtension_eq U hg]

theorem actual_orderedWord_continuous {X : Type*} [TopologicalSpace X] (N k : ℕ)
    (A : X → Matrix (Fin N) (Fin N) ℂ) (f : X → Fin k → Fin N → ℂ)
    (hA : Continuous A) (hf : Continuous f) :
    Continuous (fun x => orderedWord N k (A x) (f x)) := by
  unfold orderedWord
  split
  · split <;> exact continuous_const
  · split
    · apply Continuous.div_const
      apply continuous_finsetSum
      intro π _
      apply Continuous.mul
      · apply continuous_const.mul
        apply continuous_finsetProd
        intro j _
        exact (continuous_apply _).comp ((continuous_apply _).comp hf)
      · apply continuous_finsetProd
        intro j _
        exact (continuous_apply _).comp ((continuous_apply _).comp hA)
    · exact continuous_const

open scoped Matrix.Norms.L2Operator in
theorem actual_weighted_constantWord_continuous (β m : ℝ) (k : ℕ)
    (f : Fin k → Slot n → ℂ)
    (hgap : ∀ U : Config n, gaugeDensity β U ≠ 0 →
      ‖slack (wilsonH U)‖ ≤ 1023/1024) :
    Continuous (fun U => (gaugeDensity β U:ℂ) * fieldWord U m k f) := by
  let W := fun U : Config n =>
    orderedWord (slotCount n) k (orderedMatrix (actualMajoranaExtension U m))
      (fun j i => f j ((slotOrder n).symm i))
  have hW : Continuous W := by
    unfold W
    apply actual_orderedWord_continuous _ _ _ _ _ continuous_const
    apply continuous_matrix
    intro i j
    exact (continuous_apply _).comp ((continuous_apply _).comp
      (actualMajoranaExtension_continuous m))
  have he : (fun U => (gaugeDensity β U:ℂ) * fieldWord U m k f) =
      fun U => (gaugeDensity β U:ℂ) * W U := by
    funext U
    by_cases ha : gaugeDensity β U = 0
    · simp [ha]
    · unfold W fieldWord
      rw [actualMajoranaExtension_eq U m (hgap U ha)]
  rw [he]
  exact (Complex.continuous_ofReal.comp (actual_gaugeDensity_continuous β)).mul hW

theorem faceDeficit_continuous (p : PositiveFace n) :
    Continuous (fun U : Config n => faceDeficit U p) := by
  unfold faceDeficit
  exact (continuous_const.sub
    (actual_face_trace_continuous.comp (actual_plaquette_continuous p.1 p.2.val.1 p.2.val.2))).div_const _

theorem faceAmplitude_measurable (z τ : ℝ) (D0 : Finset (PositiveFace n)) :
    Measurable (fun U : Config n => faceAmplitude U z τ D0) := by
  unfold faceAmplitude
  apply Real.measurable_exp.comp
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro p _
  have hd := (faceDeficit_continuous p).measurable
  exact Measurable.ite (measurableSet_le measurable_const (measurable_const.mul hd))
    hd measurable_const

open scoped Matrix.Norms.L2Operator in
theorem actual_face_chord_sq (U : Config n) (p : PositiveFace n) :
    ‖(1:Mat2)-plaquette U p.1 p.2.val.1 p.2.val.2‖^2 = 2 * faceDeficit U p := by
  unfold faceDeficit
  rw [← XuGap.ActualU1GaugeAdmissionU01.plaquette_group_matrix U p.1 p.2.val.1 p.2.val.2,
    XuGap.ActualU1GaugeAdmissionU01.fundamental_chord_sq]
  ring

open scoped Matrix.Norms.L2Operator in
theorem actual_strong_face_iff (U : Config n) (p : PositiveFace n)
    (τ : ℝ) (ht : 0 ≤ τ) :
    (64*τ)^2 ≤ 2 * faceDeficit U p ↔
      64*τ ≤ ‖(1:Mat2)-plaquette U p.1 p.2.val.1 p.2.val.2‖ := by
  rw [← actual_face_chord_sq]
  constructor
  · intro h
    exact le_of_sq_le_sq h (norm_nonneg _)
  · intro h
    exact pow_le_pow_left₀ (by positivity) h 2

theorem faceDeficit_bounds (U : Config n) (p : PositiveFace n) :
    0 ≤ faceDeficit U p ∧ faceDeficit U p ≤ 2 := by
  let u := XuGap.ActualU1GaugeAdmissionU01.plaquetteGroup U p.1 p.2.val.1 p.2.val.2
  have he : fundamental u = plaquette U p.1 p.2.val.1 p.2.val.2 :=
    XuGap.ActualU1GaugeAdmissionU01.plaquette_group_matrix U p.1 p.2.val.1 p.2.val.2
  have hup := XuGap.ActualU1GaugeAdmissionU01.fundamental_trace_le u
  have hlo : -2 ≤ traceReal (fundamental u) := by
    unfold traceReal Matrix.trace
    simp only [Fin.sum_univ_two,Complex.add_re]
    change -2 ≤ (fundamental u 0 0).re + (fundamental u 1 1).re
    have h0 := XuGap.ActualSU2HaarU01.unitary_entry_norm u.val 0 0
    have h1 := XuGap.ActualSU2HaarU01.unitary_entry_norm u.val 1 1
    change ‖fundamental u 0 0‖ ≤ 1 at h0
    change ‖fundamental u 1 1‖ ≤ 1 at h1
    have a0 := (abs_le.mp (Complex.abs_re_le_norm (fundamental u 0 0))).1
    have a1 := (abs_le.mp (Complex.abs_re_le_norm (fundamental u 1 1))).1
    linarith
  rw [he] at hup hlo
  unfold faceDeficit
  constructor <;> linarith

theorem faceAmplitude_bound (U : Config n) (z τ : ℝ)
    (D0 : Finset (PositiveFace n)) (hz : 0 ≤ z) :
    faceAmplitude U z τ D0 ≤ Real.exp (2*z*D0.card) := by
  unfold faceAmplitude
  apply Real.exp_le_exp.mpr
  have hs : (∑ p ∈ D0, if (64*τ)^2 ≤ 2*faceDeficit U p then faceDeficit U p else 0)
      ≤ ∑ p ∈ D0, (2:ℝ) := by
    apply sum_le_sum
    intro p _
    split
    · exact (faceDeficit_bounds U p).2
    · norm_num
  have h0 : 0 ≤ 99/100 * z := by positivity
  have hg := mul_le_mul_of_nonneg_left hs h0
  simp only [Finset.sum_const,nsmul_eq_mul] at hg
  nlinarith [mul_nonneg hz (Nat.cast_nonneg D0.card : 0 ≤ (D0.card:ℝ))]

theorem faceAmplitude_pos (U : Config n) (z τ : ℝ) (D0 : Finset (PositiveFace n)) :
    0 < faceAmplitude U z τ D0 := Real.exp_pos _

def cyclicCoordDistance (x y : Site n) (μ : Fin 4) : ℕ :=
  let a := (coord x μ).val
  let b := (coord y μ).val
  let d := max a b - min a b
  min d (n-d)

def inBox (R : ℕ) (x y : Site n) : Prop :=
  ∀ μ : Fin 4, cyclicCoordDistance x y μ ≤ R

/-- A face meets the original microscopic torus box by one of its
four actual corners; all links and positive-axis labels are literal. -/
def faceMeetsBox (R : ℕ) (x : Site n) (p : PositiveFace n) : Prop :=
  inBox R x p.1 ∨ inBox R x (advance p.1 p.2.val.1) ∨
  inBox R x (advance p.1 p.2.val.2) ∨
  inBox R x (advance (advance p.1 p.2.val.1) p.2.val.2)

/-- Deterministic coordinate-box roster of faces, a superset of the
original Euclidean B_{2R} roster. The latter is supplied separately
by the genuine integer-lift definition in the next module. -/
noncomputable def literalFaceRoster (R : ℕ) (x : Site n) :
    Finset (PositiveFace n) := by
  classical
  exact Finset.univ.filter (faceMeetsBox (2*R) x)

theorem literalFaceRoster_mem (R : ℕ) (x : Site n) (p : PositiveFace n) :
    p ∈ literalFaceRoster R x ↔ faceMeetsBox (2*R) x p := by
  classical
  simp [literalFaceRoster]

/-- The actual receiver uses the prescribed per-site strong face roster,
not a new density or an optimized gauge-dependent choice. -/
def faceRosterMarked (U : Config n) (m z τ : ℝ)
    (D0 : Site n → Finset (PositiveFace n)) (i : Slot n) : ℝ :=
  literalMarked U m (fun x => faceAmplitude U z τ (D0 x)) i

#print axioms U07ActualTiltSource.actualPolarityExtension_continuous
#print axioms U07ActualTiltSource.actualOverlapExtension_eq
#print axioms U07ActualTiltSource.actual_gaugeDensity_continuous
#print axioms U07ActualTiltSource.actual_weighted_constantWord_continuous
#print axioms U07ActualTiltSource.faceDeficit_continuous
#print axioms U07ActualTiltSource.faceAmplitude_measurable
#print axioms U07ActualTiltSource.actual_face_chord_sq
#print axioms U07ActualTiltSource.actual_strong_face_iff
#print axioms U07ActualTiltSource.faceDeficit_bounds
#print axioms U07ActualTiltSource.faceAmplitude_bound
#print axioms U07ActualTiltSource.faceAmplitude_pos
#print axioms U07ActualTiltSource.literalFaceRoster_mem

end U07ActualTiltSource
