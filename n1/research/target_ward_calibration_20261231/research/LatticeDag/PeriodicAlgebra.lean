import LatticeDag.Compact
import LatticeDag.Exchange
import LatticeGap.Xi.Nodes

/-!
# Exact algebra of the correlation functions of P on each finite lattice

* `corr_label`, `corr_test`: `Auxiliary.corr` is linear in each label and each test function.
* `corr_even`, `corr_odd`: neighbours of definite parity exchange with their sign. Here a label has a parity if its renormalized
  polynomials have it.

Linearity needs that the integrals exist. The operator `polarity` is continuous where the slack is at most `1023/1024`. This bound is
proved here for the Wilson operator of P wherever the gauge weight is not zero (`slack_bound`). The proof is upstream's proof for A
(`actual_slack_admitted`). The one new step is `shift_switch`: a product of two links over the corner of the seams differs from the
plaquette of the cover by the central element `-1`, and the adjoint colour matrix does not see it (`omega_comm`).
Upstream proved the same bound for its own copy of P (`XuGap.MagneticGrid.fine_wilson_bounds`); that proof is not used.

Written source: `mass_gap_u03_recovered_magnetic_rows_20261229/periodic.md`, blob `b5088c37` (#1767), section Finite identity. It fixes the
parity of each slot and does not discuss that the integrals exist.
-/

noncomputable section
namespace LatticeDag.Periodic

open Filter Topology MeasureTheory GoT LatticeGap LatticeGap.Xi
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1AdjointChordU01 XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1MatrixSpectralU01 XuGap.ActualU1PolarityConvergenceU01
open scoped Matrix Matrix.Norms.L2Operator

variable {n : ℕ} [NeZero n]

/-! ## The Wilson operator of P has a gap where the gauge weight is not zero -/

/-- The colour matrix of a link with its transition function. -/
def fiber (U : Config n) (μ : Fin 4) (x : Site n) : FiberM := fiberColor (adMatrix (Magnetic.seamLink U x μ))

theorem shift_block (U : Config n) (μ : Fin 4) : Magnetic.shift U μ = blockShift (advancePerm μ) (fiber U μ) := by
  ext i j
  by_cases h1 : j.1 = advance i.1 μ <;> by_cases h2 : i.2.1 = j.2.1 <;>
    simp [Magnetic.shift, blockShift, advancePerm, fiber, fiberColor, adMatrix,
      Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply, h1, h2]

/-- The operators of P in upstream's abstract form. -/
def frame (U : Config n) : WilsonFrame (Slot n) where
  __ := actualWilsonFrame U
  T := Magnetic.shift U
  shiftL μ := by
    rw [shift_block]
    exact blockShift_unitaryL _ _ fun x => by rw [fiber, fiberColor_star, fiberColor_mul, adjoint_unitaryL, fiberColor_one]
  shiftR μ := by
    rw [shift_block]
    exact blockShift_unitaryR _ _ fun x => by rw [fiber, fiberColor_star, fiberColor_mul, adjoint_unitaryR, fiberColor_one]
  spins i j := by
    change Commute (liftSpin (gammaSpin i)) _
    unfold Commute SemiconjBy
    rw [liftSpin_block, shift_block, blockShift_mul, blockShift_mul]
    simp only [Equiv.refl_trans, Equiv.trans_refl, Equiv.refl_apply, fiber, fiber_spin_color_commute]
  signs j := by
    change Commute (liftSpin gradingSpin) _
    unfold Commute SemiconjBy
    rw [liftSpin_block, shift_block, blockShift_mul, blockShift_mul]
    simp only [Equiv.refl_trans, Equiv.trans_refl, Equiv.refl_apply, fiber, fiber_spin_color_commute]

theorem frame_H (U : Config n) : (frame U).H = Magnetic.wilsonH U := rfl

/-- The adjoint matrices of the transition functions commute. -/
theorem omega_comm (μ ν : Fin 4) :
    adMatrix (Magnetic.omega μ) * adMatrix (Magnetic.omega ν) = adMatrix (Magnetic.omega ν) * adMatrix (Magnetic.omega μ) := by
  have d0 : adMatrix Magnetic.omega0 = Matrix.diagonal ![1, -1, -1] := by
    ext i j
    change ((-(1 / 2 : ℝ) * traceReal (colorBasis i * colorBasis 0 * colorBasis j * star (colorBasis 0)) : ℝ) : ℂ) = _
    fin_cases i <;> fin_cases j <;>
      simp [traceReal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
  have d1 : adMatrix Magnetic.omega1 = Matrix.diagonal ![-1, 1, -1] := by
    ext i j
    change ((-(1 / 2 : ℝ) * traceReal (colorBasis i * colorBasis 1 * colorBasis j * star (colorBasis 1)) : ℝ) : ℂ) = _
    fin_cases i <;> fin_cases j <;>
      simp [traceReal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
  have d : ∀ μ, ∃ v, adMatrix (Magnetic.omega μ) = Matrix.diagonal v := by
    intro μ
    fin_cases μ
    · exact ⟨_, d0⟩
    · exact ⟨_, d1⟩
    · exact ⟨1, adjoint_one.trans Matrix.diagonal_one.symm⟩
    · exact ⟨1, adjoint_one.trans Matrix.diagonal_one.symm⟩
  obtain ⟨v, hv⟩ := d μ
  obtain ⟨w, hw⟩ := d ν
  rw [hv, hw, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

/-- The transition function that belongs to a step from `x`. -/
def step (x : Site n) (μ : Fin 4) : SU2 := if (coord x μ).val + 1 = n then Magnetic.omega μ else 1

omit [NeZero n] in
theorem seamLink_eq (U : Config n) (x : Site n) (μ : Fin 4) : Magnetic.seamLink U x μ = U (x, μ) * step x μ := by
  unfold Magnetic.seamLink step
  split <;> simp

theorem step_other (x : Site n) {μ ν : Fin 4} (h : μ ≠ ν) : step (advance x μ) ν = step x ν := by
  rw [step, advance_coord_other x μ ν h, step]

theorem embed_val (i : Fin n) : (Magnetic.reduce (2 * n) i).val = i.val := Nat.mod_eq_of_lt (by omega)

theorem embed_succ (i : Fin n) : (Magnetic.reduce (2 * n) i + 1).val = i.val + 1 := by
  have := i.2
  rw [Fin.val_add, embed_val, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * n by omega), Nat.mod_eq_of_lt (by omega)]

theorem reduce_embed (i : Fin n) : Magnetic.reduce n (Magnetic.reduce (2 * n) i) = i :=
  Fin.ext (by change (Magnetic.reduce (2 * n) i).val % n = _; rw [embed_val, Nat.mod_eq_of_lt i.2])

theorem reduce_succ (i : Fin n) : Magnetic.reduce n (Magnetic.reduce (2 * n) i + 1) = i + 1 :=
  Fin.ext (by change (Magnetic.reduce (2 * n) i + 1).val % n = _; rw [embed_succ, Fin.val_add, Fin.val_one', Nat.add_mod_mod])

theorem fold_embed (x : Site n) : Magnetic.fold (Magnetic.embed x) = x := by
  simp only [Magnetic.fold, Magnetic.embed, reduce_embed]

theorem fold_step (x : Site n) (μ : Fin 4) : Magnetic.fold (advance (Magnetic.embed x) μ) = advance x μ := by
  fin_cases μ <;> simp [Magnetic.fold, Magnetic.embed, advance, reduce_embed, reduce_succ]

theorem twist_embed (x : Site n) : Magnetic.twist (Magnetic.embed x) = 1 := by
  simp [Magnetic.twist, Magnetic.embed, embed_val, not_le.2 x.1.2, not_le.2 x.2.1.2]

/-- `embed x + μ` lies in the next copy only if the step crosses the seam. This holds for every size `n ≥ 1`. -/
theorem twist_step (x : Site n) (μ : Fin 4) : Magnetic.twist (advance (Magnetic.embed x) μ) = step x μ := by
  have e : ∀ i : Fin n, n ≤ i.val + 1 ↔ i.val + 1 = n := fun i => by have := i.2; omega
  fin_cases μ <;>
    simp [Magnetic.twist, Magnetic.embed, advance, step, coord, embed_val, embed_succ, e, Magnetic.omega, not_le.2 x.1.2, not_le.2 x.2.1.2]

/-- The adjoint matrix of a plaquette of the cover, from the links with their transition functions. -/
theorem plaquette_ad (U : Config n) (x : Site n) {μ ν : Fin 4} (h : μ ≠ ν) :
    adMatrix (plaquetteGroup (Magnetic.lift U) (Magnetic.embed x) μ ν) =
      adMatrix (Magnetic.seamLink U x μ * Magnetic.seamLink U (advance x μ) ν *
        (Magnetic.seamLink U x ν * Magnetic.seamLink U (advance x ν) μ)⁻¹) := by
  have c : adMatrix (step x ν) * star (adMatrix (step x μ)) = star (adMatrix (step x μ)) * adMatrix (step x ν) := by
    have c' : adMatrix (step x μ) * adMatrix (step x ν) = adMatrix (step x ν) * adMatrix (step x μ) := by
      unfold step
      split <;> split <;> simp only [adjoint_one, one_mul, mul_one, omega_comm μ ν]
    calc _ = star (adMatrix (step x μ)) * (adMatrix (step x μ) * adMatrix (step x ν)) * star (adMatrix (step x μ)) := by
          rw [← mul_assoc, adjoint_unitaryL, one_mul]
      _ = _ := by rw [c', mul_assoc, mul_assoc, adjoint_unitaryR, mul_one]
  simp only [plaquetteGroup, Magnetic.lift, fold_embed, fold_step, twist_embed, twist_step, seamLink_eq, step_other x h,
    step_other x h.symm, mul_inv_rev, inv_inv, inv_one, one_mul, mul_one, adjoint_mul, adjoint_inverse, mul_assoc]
  rw [← mul_assoc (adMatrix (step x ν)) (star (adMatrix (step x μ))), c, mul_assoc]

/-- Where the gauge weight is not zero, two shifts of P almost commute. -/
theorem shift_switch {β : ℝ} {U : Config n} (h : Magnetic.gaugeDensity β U ≠ 0) (μ ν : Fin 4) (hμν : μ < ν) :
    Switch (Magnetic.shift U μ) (Magnetic.shift U ν) (1 / 40) := by
  have hc : ∀ x, ‖adMatrix (plaquetteGroup (Magnetic.lift U) (Magnetic.embed x) μ ν) - 1‖ ≤ 1 / 40 := fun x => by
    have hx := Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 h x (Finset.mem_univ x)) μ
      (Finset.mem_univ μ)) ν (Finset.mem_univ ν)
    rw [if_pos hμν, plaquetteWeight, ← plaquette_group_matrix] at hx
    have h1 := collar_chord_lt _ (right_ne_zero_of_mul hx)
    linarith [adjoint_chord_le (plaquetteGroup (Magnetic.lift U) (Magnetic.embed x) μ ν)]
  unfold Switch
  simp only [shift_block, blockShift_mul]
  rw [advancePerm_comm ν μ, blockShift_sub]
  refine blockShift_norm_le _ _ _ (by norm_num) fun x => ?_
  let A := Magnetic.seamLink U x μ * Magnetic.seamLink U (advance x μ) ν
  let B := Magnetic.seamLink U x ν * Magnetic.seamLink U (advance x ν) μ
  have hAB : adMatrix A - adMatrix B = (adMatrix (plaquetteGroup (Magnetic.lift U) (Magnetic.embed x) μ ν) - 1) * adMatrix B := by
    rw [plaquette_ad U x hμν.ne, adjoint_mul A B⁻¹, adjoint_inverse, sub_mul, one_mul, mul_assoc, adjoint_unitaryL, mul_one]
  change ‖fiber U μ x * fiber U ν (advance x μ) - fiber U ν x * fiber U μ (advance x ν)‖ ≤ _
  simp only [fiber, fiberColor_mul, ← adjoint_mul, ← fiberColor_sub]
  refine (fiberColor_norm_le _).trans ?_
  change ‖adMatrix A - adMatrix B‖ ≤ _
  rw [hAB]
  exact (norm_mul_le _ _).trans (by rw [unitary_norm (adMatrix B) (adjoint_unitaryL B), mul_one]; exact hc x)

/-- The bound under which `polarity` is the sign of the Wilson operator of P. -/
theorem slack_bound {β : ℝ} {U : Config n} (h : Magnetic.gaugeDensity β U ≠ 0) : ‖slack (Magnetic.wilsonH U)‖ ≤ 1023 / 1024 := by
  let K := frame U
  have a := K.H_square_error (e := 1 / 40) fun i j hij => shift_switch h i j hij
  let E := K.H ^ 2 - 1 - K.gramSum
  have b : ‖E‖ ≤ 3 / 4 := by
    change ‖E‖ ≤ 30 * (1 / 40 : ℝ) at a
    linarith
  exact slack_norm_from_gram K.H K.gramSum E K.gramSum_psd K.gramSum_norm b (by simp only [E]; abel)

/-! ## The integrals of P exist -/

theorem lift_continuous : Continuous (Magnetic.lift (n := n)) :=
  continuous_pi fun _ => (continuous_const.mul (continuous_apply _)).mul continuous_const

omit [NeZero n] in
theorem seamLink_continuous (x : Site n) (μ : Fin 4) : Continuous fun U : Config n => Magnetic.seamLink U x μ := by
  simp only [seamLink_eq]
  exact (continuous_apply _).mul continuous_const

theorem magneticShift_continuous (μ : Fin 4) : Continuous fun U : Config n => Magnetic.shift U μ := by
  refine continuous_matrix fun i j => ?_
  unfold Magnetic.shift
  split
  · exact Complex.continuous_ofReal.comp ((adjColor_continuous _ _).comp (seamLink_continuous _ _))
  · exact continuous_const

theorem wilsonH_continuous : Continuous fun U : Config n => Magnetic.wilsonH U := by
  unfold Magnetic.wilsonH Magnetic.wilsonLap Magnetic.wilsonDiff
  refine continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun μ _ => ?_))
  exact (continuous_const.sub (((magneticShift_continuous (n := n) μ).add (magneticShift_continuous (n := n) μ).matrix_conjTranspose).const_smul (1/2 : ℂ))).add
    (continuous_const.mul (((magneticShift_continuous (n := n) μ).sub (magneticShift_continuous (n := n) μ).matrix_conjTranspose).const_smul (1/2 : ℂ)))

theorem gaugeDensity_continuous (β : ℝ) : Continuous (Magnetic.gaugeDensity (n := n) β) := by
  unfold Magnetic.gaugeDensity
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun μ _ => continuous_finsetProd _ fun ν _ => ?_
  have p := (plaquette_continuous (Magnetic.embed x) μ ν).comp (lift_continuous (n := n))
  split
  · exact (Real.continuous_exp.comp (continuous_const.mul (traceReal_continuous.comp p))).mul (collar_continuous.comp p)
  · exact continuous_const

/-- The matrix of P with the continuous extension of `polarity`. -/
def extension (U : Config n) (m : ℝ) : Op n :=
  charge * ((m:ℂ) • 1 + ((1-m:ℝ):ℂ) • ((1/2:ℂ) • (1 + chir * polarityExtension (Magnetic.wilsonH U))))

theorem extension_continuous (m : ℝ) : Continuous fun U : Config n => extension U m := by
  unfold extension
  exact continuous_const.mul (continuous_const.add ((((continuous_const.add (continuous_const.mul
    (polarityExtension_continuous.comp wilsonH_continuous))).const_smul (1/2 : ℂ)).const_smul ((1-m:ℝ):ℂ))))

theorem extension_eq {β : ℝ} {U : Config n} (h : Magnetic.gaugeDensity β U ≠ 0) (m : ℝ) :
    extension U m = Magnetic.majorana U m := by
  unfold extension Magnetic.majorana Magnetic.massive Magnetic.overlap polarityExtension polarity
  rw [clippedSlack_eq _ (slack_bound h)]

omit [NeZero n] in
/-- The Berezin integral is continuous in the matrix. -/
theorem berezinOf_continuous {M : Config n → Op n} (hM : Continuous M) (w : Obs n) :
    Continuous fun U => Exchange.berezinOf (M U) w := by
  simp only [Exchange.berezinOf, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  refine continuous_finsetSum _ fun l _ =>
    (orderedWord_continuous _ _ _ _ ?_ continuous_const).const_smul
      (((FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap w).coeff l) : ℂ)
  exact continuous_matrix fun i j => (continuous_apply _).comp ((continuous_apply _).comp hM)

theorem berezin_continuous (β m : ℝ) (w : Obs n) :
    Continuous fun U : Config n => (Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U m w := by
  refine ((Complex.continuous_ofReal.comp (gaugeDensity_continuous β)).mul
    (berezinOf_continuous (extension_continuous m) w)).congr fun U => ?_
  by_cases h : Magnetic.gaugeDensity β U = 0
  · simp [h]
  · simp only [Pi.mul_apply, Function.comp_apply, extension_eq h, Exchange.magnetic_eq]

/-- The integrals in `Magnetic.expect` exist. -/
theorem good_integrable (β m : ℝ) {O : Config n → Obs n} (hO : O ∈ Compact.Good n) :
    Integrable (fun U => (Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U m (O U)) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  induction hO using Submodule.span_induction with
  | mem O h =>
    obtain ⟨c, hc, w, rfl⟩ := h
    simp only [map_smul, smul_eq_mul, mul_left_comm]
    exact (hc.mul (berezin_continuous β m w)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  | zero => simp
  | add A B _ _ hA hB =>
    exact (hA.add hB).congr (Filter.Eventually.of_forall fun U => by simp only [Pi.add_apply, map_add, mul_add])
  | smul c A _ hA =>
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm]
    exact hA.const_mul c

theorem expect_add (β m : ℝ) {A B : Config n → Obs n} (hA : A ∈ Compact.Good n) (hB : B ∈ Compact.Good n) :
    Magnetic.expect β m (A + B) = Magnetic.expect β m A + Magnetic.expect β m B := by
  simp only [Magnetic.expect, Magnetic.integral, Pi.add_apply, map_add, mul_add]
  rw [integral_add (good_integrable β m hA) (good_integrable β m hB), add_div]

theorem expect_smul (β m : ℝ) (c : ℂ) (A : Config n → Obs n) : Magnetic.expect β m (c • A) = c * Magnetic.expect β m A := by
  simp only [Magnetic.expect, Magnetic.integral, Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm]
  rw [integral_const_mul, mul_div_assoc]

/-- An element of `null` does not change an expectation of P. -/
theorem expect_of_null {β m : ℝ} {A B : Config n → Obs n} {s : ℂ} (h : ∀ U, A U - s • B U ∈ Exchange.null n) :
    Magnetic.expect β m A = s * Magnetic.expect β m B := by
  have e : ∀ U, Magnetic.berezin U m (A U) = s * Magnetic.berezin U m (B U) := fun U => by
    have := h U (Magnetic.majorana U m) 1 1
    rw [← Exchange.magnetic_eq, one_mul, mul_one, map_sub, map_smul, sub_eq_zero] at this
    exact this
  rw [← expect_smul]
  unfold Magnetic.expect Magnetic.integral
  simp only [e, Pi.smul_apply, map_smul, smul_eq_mul]

/-! ## The polynomials on the cover -/

theorem good_down {O : Config (2 * n) → Obs (2 * n)} (hO : O ∈ Compact.Good (2 * n)) :
    (fun U => Magnetic.down (O (Magnetic.lift U))) ∈ Compact.Good n := by
  induction hO using Submodule.span_induction with
  | mem O h =>
    obtain ⟨c, hc, w, rfl⟩ := h
    simp only [map_smul]
    exact Compact.good_smul (hc.comp lift_continuous) _
  | zero => simpa using Compact.good_const (n := n) 0
  | add A B _ _ hA hB =>
    have heq : (fun U => Magnetic.down ((A + B) (Magnetic.lift U))) =
        (fun U => Magnetic.down (A (Magnetic.lift U))) + (fun U => Magnetic.down (B (Magnetic.lift U))) := by
      funext U; simp [Pi.add_apply, map_add]
    rw [heq]; exact (Compact.Good n).add_mem hA hB
  | smul c A _ hA =>
    have heq : (fun U => Magnetic.down ((c • A) (Magnetic.lift U))) =
        c • (fun U => Magnetic.down (A (Magnetic.lift U))) := by
      funext U; simp [Pi.smul_apply, map_smul]
    rw [heq]; exact (Compact.Good n).smul_mem c hA

theorem coverShift_continuous (μ : Fin 4) : Continuous fun U : Config n => Magnetic.coverShift U μ := by
  refine continuous_matrix fun i j => ?_
  unfold Magnetic.coverShift
  split
  · exact Complex.continuous_ofReal.comp ((adjColor_continuous _ _).comp (continuous_apply _))
  · exact continuous_const

theorem coverDiffs_continuous (ds : List (Fin 4)) : Continuous fun U : Config n => Magnetic.coverDiffs U ds := by
  induction ds with
  | nil => exact continuous_const
  | cons μ ds ih =>
    exact (((coverShift_continuous (n := n) μ).sub (coverShift_continuous (n := n) μ).matrix_conjTranspose).const_smul (1/2 : ℂ)).mul ih

theorem good_coverFactor (x : Site n) (p : Factor) : (fun U => Magnetic.coverFactor U x p) ∈ Compact.Good n := by
  obtain ⟨l | l, a⟩ := p
  · exact Compact.good_factor x (.curv l _ _, a)
  · exact Compact.good_row fun i => (continuous_apply i).comp ((continuous_apply _).comp (coverDiffs_continuous l))

theorem good_poly (a : ℝ) (y : Site (2 * n)) (Q : Raw) : (fun U : Config n => Magnetic.polyAt a U y Q) ∈ Compact.Good n := by
  refine good_down (O := fun U => FreeAlgebra.lift ℂ (fun p : Factor =>
    ((a ^ (-(p.1.weight : ℝ) / 2) : ℝ) : ℂ) • Magnetic.coverFactor U y p) Q) ?_
  induction Q using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using Compact.good_const _
  | grade1 p =>
    simp only [FreeAlgebra.lift_ι_apply]
    exact (Compact.Good _).smul_mem _ (good_coverFactor y p)
  | mul P Q hP hQ => simp only [map_mul]; exact Compact.good_mul hP hQ
  | add P Q hP hQ => simp only [map_add]; exact (Compact.Good _).add_mem hP hQ

theorem polyAt_par {p : ZMod 2} {Q : Raw} (hQ : Q ∈ Exchange.RawPar p) (a : ℝ) (U : Config n) (y : Site (2 * n)) :
    Magnetic.polyAt a U y Q ∈ Exchange.Par n p := by
  induction hQ using Submodule.span_induction with
  | zero => simp
  | add a b _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c a _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem Q hQ =>
    obtain ⟨l, hl, rfl⟩ := hQ
    subst hl
    induction l with
    | nil => simpa [word] using Exchange.Par.scalar (n := n) 1
    | cons f l ih =>
      have e : word (f :: l) = FreeAlgebra.ι ℂ f * word l := by simp [word]
      rw [e, map_mul, List.countP_cons, Nat.cast_add, add_comm]
      refine Exchange.Par.mul ?_ ih
      rw [Magnetic.polyAt, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, map_smul]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨g | g, a⟩ := f
      · simpa [Exchange.isGluino, Magnetic.coverFactor, factorAt] using Exchange.Par.scalar (n := n) _
      · have h : ∀ i, Magnetic.down (FreeAlgebra.ι ℂ i) ∈ Exchange.Par n 1 := fun i => by
          rw [Magnetic.down, FreeAlgebra.lift_ι_apply]
          exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Exchange.Par.slot _)
        simp only [Exchange.isGluino, Magnetic.coverFactor, row, map_sum, map_smul, if_true, Nat.cast_one]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

/-! ## The fields of P -/

variable {P : Programme} (X : Auxiliary P)

/-- The smeared field on the cover, from its polynomials and before the number is subtracted. -/
def smear (N : ℕ) (r : List (Fin 4) →₀ Raw) (f : Test) (U : Config (X.size N)) : Obs (X.size N) :=
  ∑ y, (P.tr.a N ^ 4 : ℂ) • r.sum fun γ Q => profile γ f (X.pos N y) • Magnetic.polyAt (P.tr.a N) U y Q

theorem field_eq (i N : ℕ) (V : Label) (f : Test) : X.field i N V f = smear X N (X.R0.ren i N V) f -
    fun _ => algebraMap ℂ _ (LatticeGap.expect (P.tr.β i N) 0 (X.R0.smear i N V f)) := rfl

theorem smear_label (N : ℕ) (r r' : List (Fin 4) →₀ Raw) (c : ℂ) (f : Test) :
    smear X N (c • r + r') f = c • smear X N r f + smear X N r' f := by
  funext U
  simp only [smear, Pi.add_apply, Pi.smul_apply, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.sum_add_index' (by simp) (by simp [smul_add]), Finsupp.sum_smul_index' (by simp), smul_add]
  congr 1
  simp only [Finsupp.sum, Finset.smul_sum, map_smul]
  exact Finset.sum_congr rfl fun γ _ => by rw [smul_comm _ c, smul_comm _ c]

theorem smear_test (N : ℕ) (r : List (Fin 4) →₀ Raw) (c : ℂ) (f g : Test) :
    smear X N r (c • f + g) = c • smear X N r f + smear X N r g := by
  funext U
  simp only [smear, Pi.add_apply, Pi.smul_apply, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_comm c, ← smul_add]
  simp only [Finsupp.sum, Compact.profile_add, Compact.profile_smul, SchwartzMap.add_apply, SchwartzMap.smul_apply, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_assoc]

theorem field_label (i N : ℕ) (V W : Label) (c : ℂ) (f : Test) :
    X.field i N (c • V + W) f = c • X.field i N V f + X.field i N W f := by
  have h := Submodule.smul_mem _ c (Compact.good_smear X.R0 i N V f)
  simp only [field_eq, map_add, map_smul, smear_label, Compact.smear_add_left, Compact.smear_smul_left,
    Compact.expect_add _ _ h (Compact.good_smear X.R0 i N W f), Compact.expect_smul]
  funext U
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub, map_mul, map_add, ← Algebra.smul_def]
  abel

theorem field_test (i N : ℕ) (V : Label) (c : ℂ) (f g : Test) :
    X.field i N V (c • f + g) = c • X.field i N V f + X.field i N V g := by
  have h := Submodule.smul_mem _ c (Compact.good_smear X.R0 i N V f)
  simp only [field_eq, smear_test, Compact.smear_add_right, Compact.smear_smul_right,
    Compact.expect_add _ _ h (Compact.good_smear X.R0 i N V g), Compact.expect_smul]
  funext U
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub, map_mul, map_add, ← Algebra.smul_def]
  abel

theorem good_field (i N : ℕ) (V : Label) (f : Test) : X.field i N V f ∈ Compact.Good (X.size N) := by
  rw [field_eq]
  refine (Compact.Good _).sub_mem ?_ (Compact.good_const _)
  have : smear X N (X.R0.ren i N V) f = ∑ y, (P.tr.a N ^ 4 : ℂ) • ∑ γ ∈ (X.R0.ren i N V).support,
      profile γ f (X.pos N y) • fun U => Magnetic.polyAt (P.tr.a N) U y (X.R0.ren i N V γ) := by
    funext U; simp [smear, Finsupp.sum, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun γ _ =>
    Submodule.smul_mem _ _ (good_poly _ x _))

/-- The product of the fields of a word. -/
def wordObs (i N : ℕ) (l : Word Label) : Config (X.size N) → Obs (X.size N) :=
  fun U => (l.map fun p => X.field i N p.1 p.2 U).prod

theorem good_word (i N : ℕ) (l : Word Label) : wordObs X i N l ∈ Compact.Good (X.size N) := by
  induction l with
  | nil => exact Compact.good_const 1
  | cons p l ih =>
    have : wordObs X i N (p :: l) = X.field i N p.1 p.2 * wordObs X i N l := by funext U; simp [wordObs]
    rw [this]
    exact Compact.good_mul (good_field X i N _ _) ih

theorem corr_split (i N : ℕ) (l₁ l₂ : Word Label) (V : Label) (f : Test) : X.corr i N (l₁ ++ (V, f) :: l₂) =
    Magnetic.expect (P.tr.β i N) 0 (wordObs X i N l₁ * X.field i N V f * wordObs X i N l₂) := by
  unfold Auxiliary.corr
  congr 1
  funext U
  simp [wordObs, mul_assoc]

theorem corr_linear (i N : ℕ) (l₁ l₂ : Word Label) {V₁ V₂ V₃ : Label} {f₁ f₂ f₃ : Test} {c : ℂ}
    (h : X.field i N V₃ f₃ = c • X.field i N V₁ f₁ + X.field i N V₂ f₂) : X.corr i N (l₁ ++ (V₃, f₃) :: l₂) =
      c * X.corr i N (l₁ ++ (V₁, f₁) :: l₂) + X.corr i N (l₁ ++ (V₂, f₂) :: l₂) := by
  have g : ∀ V f, wordObs X i N l₁ * X.field i N V f * wordObs X i N l₂ ∈ Compact.Good _ := fun V f =>
    Compact.good_mul (Compact.good_mul (good_word X i N _) (good_field X i N _ _)) (good_word X i N _)
  simp only [corr_split, h, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [expect_add _ _ (Submodule.smul_mem _ _ (g _ _)) (g _ _), expect_smul]

/-- **Linear in each label.** -/
theorem corr_label (i N : ℕ) (l₁ l₂ : Word Label) (V W : Label) (c : ℂ) (f : Test) :
    X.corr i N (l₁ ++ (c • V + W, f) :: l₂) = c * X.corr i N (l₁ ++ (V, f) :: l₂) + X.corr i N (l₁ ++ (W, f) :: l₂) :=
  corr_linear X i N l₁ l₂ (field_label X i N V W c f)

/-- **Linear in each test function.** -/
theorem corr_test (i N : ℕ) (l₁ l₂ : Word Label) (V : Label) (c : ℂ) (f g : Test) :
    X.corr i N (l₁ ++ (V, c • f + g) :: l₂) = c * X.corr i N (l₁ ++ (V, f) :: l₂) + X.corr i N (l₁ ++ (V, g) :: l₂) :=
  corr_linear X i N l₁ l₂ (field_test X i N V c f g)

/-! ## The order of the fields -/

/-- The renormalized polynomials of `V` have only words with an even (`p = 0`) or only words with an odd (`p = 1`) number of gluinos,
on each lattice. -/
def HasParity (V : Label) (p : ZMod 2) : Prop := ∀ i N γ, X.R0.ren i N V γ ∈ Exchange.RawPar p

variable {X}

theorem smear_par {V : Label} {p : ZMod 2} (h : HasParity X V p) (i N : ℕ) (f : Test) (U : Config (X.size N)) :
    smear X N (X.R0.ren i N V) f U ∈ Exchange.Par (X.size N) p :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun γ _ =>
    Submodule.smul_mem _ _ (polyAt_par (h i N γ) _ _ _)

theorem field_even {V : Label} (h : HasParity X V 0) (i N : ℕ) (f : Test) (U : Config (X.size N)) :
    X.field i N V f U ∈ Exchange.Par (X.size N) 0 :=
  sub_mem (smear_par h i N f U) (Exchange.Par.scalar _)

/-- The number that is subtracted from an odd field is zero. -/
theorem field_odd {V : Label} (h : HasParity X V 1) (i N : ℕ) (f : Test) (U : Config (X.size N)) :
    X.field i N V f U ∈ Exchange.Par (X.size N) 1 := by
  have e := Exchange.expect_odd (P.tr.β i N) 0 (Exchange.smear_par X.R0 i N (h i N) f)
  rw [field_eq, e, Pi.sub_apply, map_zero, sub_zero]
  exact smear_par h i N f U

theorem corr_swap (i N : ℕ) (l₁ l₂ : Word Label) {V W : Label} {f g : Test} {s : ℂ}
    (h : ∀ U, X.field i N V f U * X.field i N W g U - s • (X.field i N W g U * X.field i N V f U) ∈ Exchange.null _) :
    X.corr i N (l₁ ++ (V, f) :: (W, g) :: l₂) = s * X.corr i N (l₁ ++ (W, g) :: (V, f) :: l₂) := by
  refine expect_of_null fun U => ?_
  have := Exchange.null_mul_right (Exchange.null_mul_left (h U) (wordObs X i N l₁ U)) (wordObs X i N l₂ U)
  convert this using 1
  simp [wordObs, mul_assoc, mul_sub, sub_mul]

/-- **An even field exchanges with every field.** -/
theorem corr_even {V : Label} (h : HasParity X V 0) (i N : ℕ) (l₁ l₂ : Word Label) (W : Label) (f g : Test) :
    X.corr i N (l₁ ++ (V, f) :: (W, g) :: l₂) = X.corr i N (l₁ ++ (W, g) :: (V, f) :: l₂) := by
  rw [corr_swap i N l₁ l₂ (s := 1) fun U => by rw [one_smul]; exact Exchange.even_comm (field_even h i N f U) _, one_mul]

/-- **Two odd fields exchange with a minus sign.** -/
theorem corr_odd {V W : Label} (h : HasParity X V 1) (h' : HasParity X W 1) (i N : ℕ) (l₁ l₂ : Word Label) (f g : Test) :
    X.corr i N (l₁ ++ (V, f) :: (W, g) :: l₂) = -X.corr i N (l₁ ++ (W, g) :: (V, f) :: l₂) := by
  rw [corr_swap i N l₁ l₂ (s := -1) fun U => Exchange.odd_comm (field_odd h i N f U) (field_odd h' i N g U), neg_one_mul]

end LatticeDag.Periodic

