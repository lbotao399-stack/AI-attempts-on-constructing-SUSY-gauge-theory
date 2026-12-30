import Recon.Proof.TorusTwist

/-!
# The weight of the gluino is covariant (node 3)

`cconj d` transports an operator along the relabelling `cslot d` with the signs `csgn d`. It is an algebra map, continuous, and keeps the spin
matrices, so it carries the overlap operator of `U` to that of `cmove d U` as soon as it carries the four shifts (`cconj_shift`).
-/

noncomputable section
namespace Recon.Torus
open LatticeDag LatticeDag.Split LatticeGap LatticeGap.Xi LatticeMove
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1AdjointAlgebraU01

variable {n : ℕ} [NeZero n] (d : Fin 4 → ℤ)

/-- The action on operators. -/
def cconj : Op n ≃L[ℂ] Op n where
  toFun M := fun i j => csgn d i * csgn d j * M (cslot d i) (cslot d j)
  invFun M := fun i j => csgn d ((cslot d).symm i) * csgn d ((cslot d).symm j) * M ((cslot d).symm i) ((cslot d).symm j)
  map_add' M M' := by ext i j; simp [mul_add]
  map_smul' c M := by ext i j; simp; ring
  left_inv M := by
    ext i j
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    linear_combination (csgn d ((cslot d).symm j) * csgn d ((cslot d).symm j) * M i j) * csgn_sq d ((cslot d).symm i) +
      M i j * csgn_sq d ((cslot d).symm j)
  right_inv M := by
    ext i j
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    linear_combination (csgn d j * csgn d j * M i j) * csgn_sq d i + M i j * csgn_sq d j
  continuous_toFun := continuous_matrix fun _ _ => continuous_const.mul (continuous_apply_apply _ _)
  continuous_invFun := continuous_matrix fun _ _ => continuous_const.mul (continuous_apply_apply _ _)

theorem cconj_apply (M : Op n) (i j : Slot n) : cconj d M i j = csgn d i * csgn d j * M (cslot d i) (cslot d j) := rfl

theorem cconj_mul (M M' : Op n) : cconj d (M * M') = cconj d M * cconj d M' := by
  ext i j
  rw [cconj_apply, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (cslot d), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cconj_apply, cconj_apply]
  linear_combination (-(csgn d i * csgn d j * M (cslot d i) (cslot d k) * M' (cslot d k) (cslot d j))) * csgn_sq d k

theorem cconj_star (M : Op n) : cconj d (star M) = star (cconj d M) := by
  ext i j
  rw [Matrix.star_apply, cconj_apply, cconj_apply, Matrix.star_apply, star_mul', star_mul', csgn_star, csgn_star]
  ring

theorem cconj_liftSpin (S : Matrix (Fin 4) (Fin 4) ℂ) : cconj d (liftSpin S : Op n) = liftSpin S := by
  ext i j
  rw [cconj_apply]
  simp only [liftSpin, cslot, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, EmbeddingLike.apply_eq_iff_eq]
  by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2
  · have : csgn d i = csgn d j := by rw [csgn_eq, csgn_eq, h.1, h.2]
    rw [this, csgn_sq, one_mul]
  · rw [if_neg h, mul_zero]

theorem cconj_one : cconj d (1 : Op n) = 1 := by
  ext i j
  rw [cconj_apply]
  by_cases h : i = j
  · subst h; simp [csgn_sq]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne ((cslot d).injective.ne h), mul_zero]

theorem cconj_pow (M : Op n) (k : ℕ) : cconj d (M ^ k) = cconj d M ^ k := by
  induction k with
  | zero => simp [cconj_one]
  | succ k ih => rw [pow_succ, cconj_mul, ih, pow_succ]

/-! ## The shifts -/

theorem shift_advance {m : ℕ} [NeZero m] (x : Site m) (μ : Fin 4) : shiftSite d (advance x μ) = advance (shiftSite d x) μ :=
  (LatticeMove.translate d).step x μ

/-- A link with its transition function in the adjoint representation. -/
theorem adj_seam (U : Config n) (x : Site n) (μ : Fin 4) (a b : Fin 3) :
    (adjColor (Magnetic.seamLink U x μ) a b : ℂ) = adjColor (U (x, μ)) a b * ysgn (advance (Magnetic.embed x) μ) b := by
  change adMatrix (Magnetic.seamLink U x μ) a b = adMatrix (U (x, μ)) a b * _
  rw [Periodic.seamLink_eq, ← Periodic.twist_step, adjoint_mul, adj_twist, Matrix.mul_diagonal]

theorem adj_cmove (U : Config n) (x : Site n) (μ : Fin 4) (a b : Fin 3) :
    (adjColor (cmove d U (x, μ)) a b : ℂ) = ysgn (shiftSite d (Magnetic.embed x)) a * adjColor (U (shiftSite d x, μ)) a b *
      ysgn (shiftSite d (Magnetic.embed x)) b := by
  change adMatrix (cmove d U (x, μ)) a b = _ * adMatrix (U (shiftSite d x, μ)) a b * _
  have hs : star (Matrix.diagonal fun c => (ysgn (shiftSite d (Magnetic.embed x)) c : ℂ)) =
      Matrix.diagonal fun c => (ysgn (shiftSite d (Magnetic.embed x)) c : ℂ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun c => Complex.conj_ofReal _)
  simp only [cmove, Magnetic.lift, fold_shift, Periodic.fold_embed]
  rw [adjoint_mul, adjoint_mul, adjoint_inverse, adj_twist, hs, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The two ways to read the copy of `x + d + μ`. -/
theorem seam_sign (x : Site n) (μ : Fin 4) (b : Fin 3) :
    ysgn (shiftSite d (Magnetic.embed (advance x μ))) b * ysgn (advance (Magnetic.embed (shiftSite d x)) μ) b =
      ysgn (shiftSite d (Magnetic.embed x)) b * ysgn (advance (Magnetic.embed x) μ) b := by
  have h1 := ysgn_shift d (advance (Magnetic.embed x) μ) b
  have h2 := ysgn_shift (Pi.single μ 1) (shiftSite d (Magnetic.embed x)) b
  rw [Periodic.fold_step, shift_advance] at h1
  rw [← advance_eq, ← advance_eq, fold_shift, Periodic.fold_embed, h1] at h2
  have s1 := ysgn_sq (advance (Magnetic.embed x) μ) b
  have s2 := ysgn_sq (advance (Magnetic.embed (shiftSite d x)) μ) b
  generalize ysgn (shiftSite d (Magnetic.embed (advance x μ))) b = p at *
  generalize ysgn (advance (Magnetic.embed (shiftSite d x)) μ) b = q at *
  generalize ysgn (shiftSite d (Magnetic.embed x)) b = r at *
  generalize ysgn (advance (Magnetic.embed x) μ) b = s at *
  linear_combination (s * q) * h2 - (p * q) * s1 + (r * s) * s2

theorem cconj_shift (U : Config n) (μ : Fin 4) : cconj d (Magnetic.shift U μ) = Magnetic.shift (cmove d U) μ := by
  ext i j
  rw [cconj_apply]
  simp only [Magnetic.shift, cslot, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, ← shift_advance,
    EmbeddingLike.apply_eq_iff_eq]
  by_cases h : j.1 = advance i.1 μ ∧ i.2.1 = j.2.1
  · have e : (ysgn (shiftSite d (Magnetic.embed (advance i.1 μ))) j.2.2 : ℂ) * ysgn (advance (Magnetic.embed (shiftSite d i.1)) μ) j.2.2 =
        ysgn (shiftSite d (Magnetic.embed i.1)) j.2.2 * ysgn (advance (Magnetic.embed i.1) μ) j.2.2 := by
      exact_mod_cast seam_sign d i.1 μ j.2.2
    rw [if_pos h, if_pos h, adj_seam, adj_seam, adj_cmove, csgn_eq, csgn_eq, h.1]
    linear_combination ((ysgn (shiftSite d (Magnetic.embed i.1)) i.2.2 : ℂ) * adjColor (U (shiftSite d i.1, μ)) i.2.2 j.2.2) * e
  · rw [if_neg h, if_neg h, mul_zero]

/-! ## The overlap operator -/

theorem cconj_H (U : Config n) : cconj d (Magnetic.wilsonH U) = Magnetic.wilsonH (cmove d U) := by
  simp only [Magnetic.wilsonH, Magnetic.wilsonLap, Magnetic.wilsonDiff, chir, cconj_mul, cconj_liftSpin, map_add, map_sub, map_neg, map_smul,
    map_sum, cconj_one, cconj_star, cconj_shift]

theorem cconj_slack (H : Op n) : cconj d (slack H) = slack (cconj d H) := by
  simp only [slack, map_sub, map_smul, cconj_one, cconj_pow]

theorem cconj_polarity (H : Op n) : cconj d (polarity H) = polarity (cconj d H) := by
  unfold polarity
  rw [cconj_mul, map_smul, ContinuousLinearEquiv.map_tsum]
  simp only [map_smul, cconj_pow, cconj_slack]

theorem cconj_majorana (U : Config n) (m : ℝ) : cconj d (Magnetic.majorana U m) = Magnetic.majorana (cmove d U) m := by
  simp only [Magnetic.majorana, charge, Magnetic.massive, Magnetic.overlap, chir, cconj_mul, cconj_liftSpin, map_add, map_smul, cconj_one,
    cconj_polarity, cconj_H]

/-- **Node 3.** -/
theorem majoranaMove : MajoranaMove := fun n _ d U m i j => by
  rw [← cconj_majorana, cconj_apply]
  linear_combination (-(csgn d j * csgn d j * Magnetic.majorana U m (cslot d i) (cslot d j))) * csgn_sq d i -
    Magnetic.majorana U m (cslot d i) (cslot d j) * csgn_sq d j

example : MajoranaMove := majoranaMove

end Recon.Torus
#print axioms Recon.Torus.majoranaMove
