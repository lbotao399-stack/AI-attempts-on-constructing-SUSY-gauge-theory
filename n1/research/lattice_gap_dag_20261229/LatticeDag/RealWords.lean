import LatticeDag.PeriodicAlgebra
import XuGap.ActualU2SourceRank
import XuGap.ActualU2VacuumSign

/-!
# Words of the gluino with a real Berezin integral

The spin matrix `J` is real with determinant one and `J² = -1`. If the matrix `M` in the weight satisfies `conj M = Jᵀ M J`, then the
complex conjugate of the integral of a word is the integral of the word in which each slot is replaced by its partner under `J`
(`berezinOf_conj`). So the integral of `O` is real if `O` has real coefficients and is fixed by this replacement (`RealWord`).

`quat` contains the matrices with `conj B * J = J * B`. They form a closed real algebra, and the Majorana matrix of P is in it wherever
the gauge weight is not zero (`magnetic_conj`). For A this is upstream's `actual_majorana_conj`.
-/

noncomputable section
namespace LatticeDag.RealWords

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2SpinReality XuGap.ActualU2JDet XuGap.ActualU2VacuumSign
open XuGap.ActualU2SourceRank XuGap.ActualU1BlockShiftU01 XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1PolarityConvergenceU01
open LatticeGap LatticeDag.Exchange LatticeDag.Periodic
open scoped Matrix Matrix.L2OpNorm

set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n]

/-! ## The matrix in the weight -/

/-- The matrices with `conj B * J = J * B`. -/
def quat (n : ℕ) [NeZero n] : Subalgebra ℝ (Op n) where
  carrier := {B | B.map (starRingEnd ℂ) * J = J * B}
  mul_mem' {A B} hA hB := by
    change (A * B).map (starRingEnd ℂ) * J = J * (A * B)
    change A.map (starRingEnd ℂ) * J = J * A at hA
    change B.map (starRingEnd ℂ) * J = J * B at hB
    rw [Matrix.map_mul, mul_assoc, hB, ← mul_assoc, hA, mul_assoc]
  add_mem' {A B} hA hB := by
    change (A + B).map (starRingEnd ℂ) * J = J * (A + B)
    change A.map (starRingEnd ℂ) * J = J * A at hA
    change B.map (starRingEnd ℂ) * J = J * B at hB
    rw [Matrix.map_add _ (map_add _), add_mul, hA, hB, mul_add]
  algebraMap_mem' r := by
    change (algebraMap ℝ (Op n) r).map (starRingEnd ℂ) * J = J * algebraMap ℝ (Op n) r
    rw [← Algebra.commutes r J]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]

theorem quat_iff {B : Op n} : B ∈ quat n ↔ B.map (starRingEnd ℂ) * J = J * B := Iff.rfl

theorem quat_smul (r : ℝ) {B : Op n} (h : B ∈ quat n) : (r : ℂ) • B ∈ quat n := by
  have := (quat n).smul_mem h r
  rwa [← algebraMap_smul ℂ r B] at this

theorem quat_scale {c : ℂ} (hc : c.im = 0) {B : Op n} (h : B ∈ quat n) : c • B ∈ quat n := by
  rw [show c = (c.re : ℂ) from Complex.ext rfl hc]; exact quat_smul _ h

/-- A real matrix that commutes with `J`. -/
theorem quat_real {B : Op n} (h : B.map (starRingEnd ℂ) = B) (hJ : B * J = J * B) : B ∈ quat n := by rw [quat_iff, h, hJ]

theorem quat_closed : IsClosed (quat n : Set (Op n)) :=
  isClosed_eq ((continuous_id.matrix_map Complex.continuous_conj).mul continuous_const) (continuous_const.mul continuous_id)

theorem quat_chir : chir ∈ quat n := quat_real chir_real chir_J_commute

theorem quat_gamma (μ : Fin 4) : liftSpin (gammaSpin μ) ∈ quat n := by
  rw [quat_iff, ← lift_gamma_J μ]
  congr 1
  ext ⟨x, a, c⟩ ⟨y, b, d⟩
  simp only [Matrix.map_apply, Matrix.transpose_apply, liftSpin, eq_comm (a := y), eq_comm (a := d)]
  split
  · fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [gammaSpin]
  · simp

theorem quat_charge : charge ∈ quat n := by
  refine quat_real charge_real ?_
  rw [charge_eq, neg_mul, neg_mul, mul_neg, mul_assoc, chir_J_commute, ← mul_assoc]

theorem shift_J (U : Config n) (μ : Fin 4) : Magnetic.shift U μ * J = J * Magnetic.shift U μ := by
  unfold J
  rw [liftSpin_block, Periodic.shift_block, blockShift_mul, blockShift_mul]
  simp only [Equiv.refl_trans, Equiv.trans_refl, Equiv.refl_apply, fiber, fiber_spin_color_commute]

theorem shift_real (U : Config n) (μ : Fin 4) : (Magnetic.shift U μ).map (starRingEnd ℂ) = Magnetic.shift U μ := by
  ext i j
  simp only [Matrix.map_apply, Magnetic.shift]
  split <;> simp

theorem quat_shift (U : Config n) (μ : Fin 4) : Magnetic.shift U μ ∈ quat n := quat_real (shift_real U μ) (shift_J U μ)

theorem quat_shift_star (U : Config n) (μ : Fin 4) : star (Magnetic.shift U μ) ∈ quat n := by
  have hJ : star (J (n := n)) = -J := by
    rw [← J_transpose, ← congrArg Matrix.transpose J_real]; rfl
  refine quat_real ?_ ?_
  · have h := congrArg Matrix.transpose (shift_real U μ)
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.star_apply, Complex.star_def] at this ⊢
    rw [this, this]
  · have h := congrArg star (shift_J U μ)
    rw [star_mul, star_mul, hJ, neg_mul, mul_neg, neg_inj] at h
    exact h.symm

theorem quat_H (U : Config n) : Magnetic.wilsonH U ∈ quat n := by
  have half : (1 / 2 : ℂ).im = 0 := by norm_num
  refine mul_mem quat_chir (add_mem (neg_mem (one_mem _)) (sum_mem fun μ _ => add_mem ?_ (mul_mem (quat_gamma μ) ?_)))
  · exact sub_mem (one_mem _) (quat_scale half (add_mem (quat_shift U μ) (quat_shift_star U μ)))
  · exact quat_scale half (sub_mem (quat_shift U μ) (quat_shift_star U μ))

theorem quat_majorana {β : ℝ} {U : Config n} (h : Magnetic.gaugeDensity β U ≠ 0) (m : ℝ) : Magnetic.majorana U m ∈ quat n := by
  have hZ : slack (Magnetic.wilsonH U) ∈ quat n := by
    exact sub_mem (one_mem _) (quat_scale (by norm_num) (pow_mem (quat_H U) 2))
  have hS : polarity (Magnetic.wilsonH U) ∈ quat n := by
    refine mul_mem (quat_scale (by norm_num) (quat_H U)) ?_
    have hs := (XuGap.ActualU2PfaffianBinomial.binMatrix_abs_summable _ ((slack_bound h).trans_lt (by norm_num))).of_norm.hasSum
    exact quat_closed.mem_of_tendsto hs (.of_forall fun t => sum_mem fun k _ => quat_smul _ (pow_mem hZ k))
  exact mul_mem quat_charge (add_mem (quat_smul m (one_mem _))
    (quat_smul (1 - m) (quat_scale (by norm_num) (add_mem (one_mem _) (mul_mem quat_chir hS)))))

/-- The Majorana matrix of P. -/
theorem magnetic_conj {β : ℝ} {U : Config n} (h : Magnetic.gaugeDensity β U ≠ 0) (m : ℝ) :
    (Magnetic.majorana U m).map star = Jᵀ * Magnetic.majorana U m * J := by
  have := congrArg (· * J) (quat_iff.1 (quat_majorana h m))
  simp only [mul_assoc, J_square, mul_neg, mul_one] at this
  rw [J_transpose, neg_mul, neg_mul, mul_assoc]
  exact neg_eq_iff_eq_neg.1 this

/-! ## Words -/

theorem orderedWord_star (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ) :
    star (orderedWord N k A f) = orderedWord N k (A.map star) fun j i => star (f j i) := by
  unfold orderedWord
  split
  · split <;> simp
  · split
    · simp [map_sum, map_prod]
    · simp

theorem orderedWord_scale (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (c : Fin k → ℂ) (f : Fin k → Fin N → ℂ) :
    orderedWord N k A (fun j i => c j * f j i) = (∏ j, c j) * orderedWord N k A f := by
  unfold orderedWord
  split
  · split
    · rename_i h; subst h; simp
    · simp
  · split
    · simp only [Finset.prod_mul_distrib]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun π _ => by ring
    · simp

theorem berezinOf_ofFn (M : Op n) (k : ℕ) (g : Fin k → Slot n) : berezinOf M (mon (List.ofFn g)) =
    orderedWord (slotCount n) k (orderedMatrix M) fun j i => if (slotOrder n).symm i = g j then 1 else 0 := by
  have key : ∀ (l : List (Slot n)) (h : l.length = k), berezinOf M (mon l) =
      orderedWord (slotCount n) k (orderedMatrix M) fun j i => if (slotOrder n).symm i = l.get (Fin.cast h.symm j) then 1 else 0 := by
    rintro l rfl
    exact berezinOf_mon M l
  rw [key _ (List.length_ofFn)]
  simp

/-- The partner of a slot under `J`, and its sign. -/
def partner (i : Slot n) : Slot n := (i.1, ![1, 0, 3, 2] i.2.1, i.2.2)
def sgn (i : Slot n) : ℝ := (![-1, 1, -1, 1] : Fin 4 → ℝ) i.2.1

theorem partner_row (i j : Slot n) : (if j = i then 1 else 0 : ℂ) = sgn i * J (partner i) j := by
  obtain ⟨x, a, c⟩ := i
  obtain ⟨y, b, d⟩ := j
  by_cases h1 : y = x
  · by_cases h2 : d = c
    · subst h1 h2
      fin_cases a <;> fin_cases b <;> simp [sgn, partner, J, liftSpin, spinJ]
    · simp [sgn, partner, J, liftSpin, h2, Ne.symm h2]
  · simp [sgn, partner, J, liftSpin, h1, Ne.symm h1]

/-- The replacement of each slot by its partner. -/
def turnJ : Obs n →ₐ[ℂ] Obs n := FreeAlgebra.lift ℂ fun i => (sgn i : ℂ) • FreeAlgebra.ι ℂ (partner i)

theorem turnJ_ι (i : Slot n) : turnJ (FreeAlgebra.ι ℂ i) = (sgn i : ℂ) • FreeAlgebra.ι ℂ (partner i) := by simp [turnJ]

theorem turnJ_mon (k : ℕ) (g : Fin k → Slot n) :
    turnJ (mon (List.ofFn g)) = (∏ j, (sgn (g j) : ℂ)) • mon (List.ofFn fun j => partner (g j)) := by
  induction k with
  | zero => simp [mon]
  | succ k ih =>
    rw [List.ofFn_succ, mon_cons, map_mul, turnJ_ι, ih, List.ofFn_succ, mon_cons, Fin.prod_univ_succ, smul_mul_smul_comm]

theorem berezinOf_mon_conj {M : Op n} (hM : M.map star = Jᵀ * M * J) (l : List (Slot n)) :
    star (berezinOf M (mon l)) = berezinOf M (turnJ (mon l)) := by
  obtain ⟨k, g, rfl⟩ : ∃ (k : ℕ) (g : Fin k → Slot n), l = List.ofFn g := ⟨l.length, l.get, (List.ofFn_get l).symm⟩
  have h : (orderedMatrix M).map star = (orderedMatrix J)ᵀ * orderedMatrix M * orderedMatrix J := by
    rw [← ordered_conj, hM, ordered_mul, ordered_mul, ordered_transpose]
  rw [turnJ_mon, map_smul, berezinOf_ofFn, berezinOf_ofFn, orderedWord_star, h, smul_eq_mul, ← orderedWord_scale]
  have e : (fun (j : Fin k) (i : Fin (slotCount n)) => star (if (slotOrder n).symm i = g j then (1 : ℂ) else 0)) =
      fun j => (fun i => (sgn (g j) : ℂ) * if (slotOrder n).symm i = partner (g j) then 1 else 0) ᵥ* orderedMatrix J := by
    funext j i
    have := partner_row (g j) ((slotOrder n).symm i)
    rw [show star (if (slotOrder n).symm i = g j then (1 : ℂ) else 0) = if (slotOrder n).symm i = g j then 1 else 0 by
      split <;> simp, this]
    simp only [Matrix.vecMul, dotProduct, orderedMatrix]
    rw [← Equiv.sum_comp (slotOrder n)]
    simp
  rw [e, orderedWord_all_rank_congr, ordered_J_det, one_mul]

/-- The polynomials with real coefficients. -/
def realPart (n : ℕ) [NeZero n] : Subalgebra ℝ (Obs n) := Algebra.adjoin ℝ (Set.range (FreeAlgebra.ι ℂ))

theorem berezinOf_conj {M : Op n} (hM : M.map star = Jᵀ * M * J) {O : Obs n} (hO : O ∈ realPart n) :
    star (berezinOf M O) = berezinOf M (turnJ O) := by
  have h : O ∈ Submodule.span ℝ (Submonoid.closure (Set.range (FreeAlgebra.ι ℂ (X := Slot n))) : Set (Obs n)) := by
    rw [← Algebra.adjoin_eq_span]; exact hO
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    obtain ⟨l, rfl⟩ : ∃ l' : List (Slot n), l = l'.map (FreeAlgebra.ι ℂ) := by
      clear hx hO
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons a l ih =>
        obtain ⟨l', rfl⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        obtain ⟨i, rfl⟩ := hl a (List.mem_cons_self)
        exact ⟨i :: l', rfl⟩
    exact berezinOf_mon_conj hM l
  | zero => simp
  | add x y hx hy ihx ihy =>
    have m : ∀ z ∈ Submodule.span ℝ (Submonoid.closure (Set.range (FreeAlgebra.ι ℂ (X := Slot n))) : Set (Obs n)), z ∈ realPart n := by
      intro z hz; rw [← Algebra.adjoin_eq_span] at hz; exact hz
    rw [map_add, star_add, ihx (m x hx), ihy (m y hy), map_add, map_add]
  | smul r x hx ih =>
    have m : x ∈ realPart n := by rw [← Algebra.adjoin_eq_span] at hx; exact hx
    rw [← algebraMap_smul ℂ r x, map_smul, map_smul, map_smul, star_smul, ih m]
    simp

/-- Real coefficients, and fixed by the replacement. -/
def RealWord (n : ℕ) [NeZero n] : Subalgebra ℝ (Obs n) :=
  realPart n ⊓ AlgHom.equalizer (turnJ.restrictScalars ℝ) (AlgHom.id ℝ (Obs n))

theorem realWord_iff {O : Obs n} : O ∈ RealWord n ↔ O ∈ realPart n ∧ turnJ O = O := Iff.rfl

theorem realWord_smul (r : ℝ) {O : Obs n} (h : O ∈ RealWord n) : (r : ℂ) • O ∈ RealWord n := by
  have := (RealWord n).smul_mem h r
  rwa [← algebraMap_smul ℂ r O] at this

theorem berezinOf_real {M : Op n} (hM : M.map star = Jᵀ * M * J) {O : Obs n} (hO : O ∈ RealWord n) : (berezinOf M O).im = 0 := by
  have h := berezinOf_conj hM hO.1
  rw [(realWord_iff.1 hO).2] at h
  exact Complex.conj_eq_iff_im.1 h

end LatticeDag.RealWords
#print axioms LatticeDag.RealWords.magnetic_conj
#print axioms LatticeDag.RealWords.berezinOf_real
