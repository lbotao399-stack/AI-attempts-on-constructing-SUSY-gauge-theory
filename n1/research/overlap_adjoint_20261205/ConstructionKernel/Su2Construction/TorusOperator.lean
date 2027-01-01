import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Su2Construction.TorusMirror
import XuGap.ActualU2SpinReality

/-! Adapted from n1/research/lattice_moves_20261230/LatticeMove/ReflectOp.lean
at 7b56eecdfacc9c327b71d1d26bb0ee3ee80b19ae (Hope7Happiness,
Claude Opus 5.6). Only the finite identities are needed. This file
does not import any reconstruction or mass-gap theorem. -/
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU2SpinReality
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace XuGap.Su2Construction.Torus

set_option maxHeartbeats 1500000

/-! ## Spin matrices over the Gaussian integers -/

-- Same revision, lattice_gap_dag_20261229/LatticeDag/Symmetry.lean, lines 50–67.
namespace Symmetry
def spinTable : Fin 4 → Fin 4 → Fin 4 → GaussianInt :=
  ![![![0,0,⟨0,1⟩,0], ![0,0,0,⟨0,-1⟩], ![⟨0,1⟩,0,0,0], ![0,⟨0,-1⟩,0,0]],
    ![![0,0,-1,0], ![0,0,0,-1], ![-1,0,0,0], ![0,-1,0,0]],
    ![![0,0,0,⟨0,-1⟩], ![0,0,⟨0,-1⟩,0], ![0,⟨0,-1⟩,0,0], ![⟨0,-1⟩,0,0,0]],
    ![![0,0,0,-1], ![0,0,1,0], ![0,1,0,0], ![-1,0,0,0]]]

theorem spin_table (μ i j : Fin 4) : (chargeSpin * gammaSpin μ) i j = GaussianInt.toComplex (spinTable μ i j) := by
  have hc : chargeSpin = !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chargeSpin, spinJ, gradingSpin, Matrix.mul_apply, Fin.sum_univ_four]
  rw [hc, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [gammaSpin, spinTable, GaussianInt.toComplex_def]

theorem spin_inv (μ : Fin 4) (α γ : Fin 4) :
    ∑ β, star ((chargeSpin * gammaSpin μ) α β) * (chargeSpin * gammaSpin μ) β γ = if α = γ then 1 else 0 := by
  have h : ∀ μ α γ, ∑ β, star (spinTable μ α β) * spinTable μ β γ = if α = γ then 1 else 0 := by decide
  have := congrArg GaussianInt.toComplex (h μ α γ)
  simpa only [spin_table, map_sum, map_mul, GaussianInt.toComplex_star, apply_ite GaussianInt.toComplex, map_one, map_zero] using this
end Symmetry

def Γ (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := chargeSpin * gammaSpin μ

def gammaTable : Fin 4 → Fin 4 → Fin 4 → GaussianInt :=
  ![![![0,0,0,⟨0,-1⟩], ![0,0,⟨0,-1⟩,0], ![0,⟨0,1⟩,0,0], ![⟨0,1⟩,0,0,0]],
    ![![0,0,0,-1], ![0,0,1,0], ![0,1,0,0], ![-1,0,0,0]],
    ![![0,0,⟨0,-1⟩,0], ![0,0,0,⟨0,1⟩], ![⟨0,1⟩,0,0,0], ![0,⟨0,-1⟩,0,0]],
    ![![0,0,1,0], ![0,0,0,1], ![1,0,0,0], ![0,1,0,0]]]
def gradeTable : Fin 4 → Fin 4 → GaussianInt := ![![1,0,0,0], ![0,1,0,0], ![0,0,-1,0], ![0,0,0,-1]]
def chargeTable : Fin 4 → Fin 4 → GaussianInt := ![![0,-1,0,0], ![1,0,0,0], ![0,0,0,1], ![0,0,-1,0]]

theorem gamma_table (μ i j : Fin 4) : gammaSpin μ i j = GaussianInt.toComplex (gammaTable μ i j) := by
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [gammaSpin, gammaTable, GaussianInt.toComplex_def]
theorem grade_table (i j : Fin 4) : gradingSpin i j = GaussianInt.toComplex (gradeTable i j) := by
  fin_cases i <;> fin_cases j <;> simp [gradingSpin, gradeTable]
theorem charge_table (i j : Fin 4) : chargeSpin i j = GaussianInt.toComplex (chargeTable i j) := by
  fin_cases i <;> fin_cases j <;> simp [chargeSpin, spinJ, gradingSpin, chargeTable, Matrix.mul_apply, Fin.sum_univ_four]

theorem Γ_left (μ : Fin 4) : (Γ μ).map star * Γ μ = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact Symmetry.spin_inv μ i j
theorem Γ_right (μ : Fin 4) : Γ μ * (Γ μ).map star = 1 := Matrix.mul_eq_one_comm.1 (Γ_left μ)

theorem Γ_gamma (μ ν : Fin 4) :
    (Γ μ).map star * (gammaSpin ν).map star * Γ μ = (if ν = μ then (-1 : ℂ) else 1) • gammaSpin ν := by
  have h : ∀ μ ν i j : Fin 4, ∑ b, (∑ a, star (Symmetry.spinTable μ i a) * star (gammaTable ν a b)) * Symmetry.spinTable μ b j =
      (if ν = μ then -1 else 1) * gammaTable ν i j := by decide
  ext i j
  have := congrArg GaussianInt.toComplex (h μ ν i j)
  simp only [map_sum, map_mul, GaussianInt.toComplex_star, ← Symmetry.spin_table, ← gamma_table] at this
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Γ]
  simp only [Matrix.mul_apply] at this
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · split <;> simp

theorem Γ_grade (μ : Fin 4) : (Γ μ).map star * gradingSpin.map star * Γ μ = -gradingSpin := by
  have h : ∀ μ i j : Fin 4, ∑ b, (∑ a, star (Symmetry.spinTable μ i a) * star (gradeTable a b)) * Symmetry.spinTable μ b j =
      -gradeTable i j := by decide
  ext i j
  have := congrArg GaussianInt.toComplex (h μ i j)
  simp only [map_sum, map_mul, map_neg, GaussianInt.toComplex_star, ← Symmetry.spin_table, ← grade_table] at this
  simp only [Matrix.mul_apply] at this
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.neg_apply, Γ]
  exact this

theorem Γ_charge (μ : Fin 4) : (Γ μ)ᵀ * chargeSpin.map star * Γ μ = -chargeSpin := by
  have h : ∀ μ i j : Fin 4, ∑ b, (∑ a, Symmetry.spinTable μ a i * star (chargeTable a b)) * Symmetry.spinTable μ b j =
      -chargeTable i j := by decide
  ext i j
  have := congrArg GaussianInt.toComplex (h μ i j)
  simp only [map_sum, map_mul, map_neg, GaussianInt.toComplex_star, ← Symmetry.spin_table, ← charge_table] at this
  simp only [Matrix.mul_apply] at this
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Matrix.neg_apply, Γ]
  exact this

/-! ## The antilinear map on operators -/

variable {n : ℕ} [NeZero n]

theorem lift_left (μ : Fin 4) : liftSpin (n := n) ((Γ μ).map star) * liftSpin (Γ μ) = 1 := by
  rw [liftSpin_mul, Γ_left, liftSpin_one]
theorem lift_right (μ : Fin 4) : liftSpin (n := n) (Γ μ) * liftSpin ((Γ μ).map star) = 1 := by
  rw [liftSpin_mul, Γ_right, liftSpin_one]

theorem continuous_Q (μ : Fin 4) : Continuous (Q (n := n) μ) := by
  refine continuous_matrix fun i j => ?_
  exact continuous_const.mul (continuous_star.comp (continuous_apply_apply _ _))

def phi (μ : Fin 4) (M : Op n) : Op n := liftSpin ((Γ μ).map star) * Q μ M * liftSpin (Γ μ)

theorem phi_phi (μ : Fin 4) (M : Op n) : phi μ (phi μ M) = M := by
  have e : ((Γ μ).map star).map star = Γ μ := by ext; simp
  simp only [phi, Q_mul, Q_lift, Q_Q, e]
  calc _ = (liftSpin ((Γ μ).map star) * liftSpin (Γ μ)) * M * (liftSpin ((Γ μ).map star) * liftSpin (Γ μ)) := by
        simp only [Matrix.mul_assoc]
    _ = M := by rw [lift_left, one_mul, mul_one]

theorem continuous_phi (μ : Fin 4) : Continuous (phi (n := n) μ) :=
  (continuous_const.matrix_mul (continuous_Q μ)).matrix_mul continuous_const

/-- The map as a continuous antilinear equivalence. -/
def Φ (μ : Fin 4) : Op n ≃SL[starRingEnd ℂ] Op n where
  toFun := phi μ
  invFun := phi μ
  map_add' M M' := by simp only [phi, Q_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp only [phi, Q_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
  left_inv := phi_phi μ
  right_inv := phi_phi μ
  continuous_toFun := continuous_phi μ
  continuous_invFun := continuous_phi μ

theorem Φ_apply (μ : Fin 4) (M : Op n) : Φ μ M = liftSpin ((Γ μ).map star) * Q μ M * liftSpin (Γ μ) := rfl

theorem Φ_mul (μ : Fin 4) (M M' : Op n) : Φ μ (M * M') = Φ μ M * Φ μ M' := by
  simp only [Φ_apply, Q_mul]
  calc _ = liftSpin ((Γ μ).map star) * Q μ M * (liftSpin (Γ μ) * liftSpin ((Γ μ).map star)) * Q μ M' * liftSpin (Γ μ) := by
        rw [lift_right, mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem Φ_one (μ : Fin 4) : Φ μ (1 : Op n) = 1 := by
  have : Q μ (1 : Op n) = 1 := by
    rw [← liftSpin_one, Q_lift]; refine congrArg _ ?_; ext i j; simp [Matrix.one_apply, apply_ite star]
  rw [Φ_apply, this, mul_one, lift_left]

theorem Φ_pow (μ : Fin 4) (M : Op n) (k : ℕ) : Φ μ (M ^ k) = Φ μ M ^ k := by
  induction k with
  | zero => simp [Φ_one]
  | succ k ih => rw [pow_succ, Φ_mul, ih, pow_succ]

theorem Φ_lift (μ : Fin 4) (S : Matrix (Fin 4) (Fin 4) ℂ) :
    Φ μ (liftSpin (n := n) S) = liftSpin ((Γ μ).map star * S.map star * Γ μ) := by
  rw [Φ_apply, Q_lift, liftSpin_mul, liftSpin_mul]

theorem Φ_smul (μ : Fin 4) (c : ℂ) (M : Op n) : Φ μ (c • M) = star c • Φ μ M := map_smulₛₗ (Φ μ) c M

/-- An operator that commutes with the spin matrices keeps only its site part. -/
theorem Φ_comm (μ : Fin 4) {M K : Op n} (h : Q μ M = K) (hK : liftSpin (Γ μ) * K = K * liftSpin (Γ μ)) : Φ μ M = K := by
  rw [Φ_apply, h, Matrix.mul_assoc, ← hK, ← Matrix.mul_assoc, lift_left, one_mul]

theorem Φ_lap (μ ν : Fin 4) (U : Config n) : Φ μ (wilsonLap U ν) = wilsonLap (rcfg μ U) ν := by
  refine Φ_comm μ ?_ (liftSpin_lap_commute _ _ _)
  have h1 : Q μ (1 : Op n) = 1 := by
    rw [← liftSpin_one, Q_lift]; refine congrArg _ ?_; ext i j; simp [Matrix.one_apply, apply_ite star]
  have e : wilsonLap U ν = 1 + (-(1/2 : ℂ)) • (shift U ν + star (shift U ν)) := by rw [wilsonLap, neg_smul, sub_eq_add_neg]
  have e' : wilsonLap (rcfg μ U) ν = 1 + (-(1/2 : ℂ)) • (shift (rcfg μ U) ν + star (shift (rcfg μ U) ν)) := by
    rw [wilsonLap, neg_smul, sub_eq_add_neg]
  rw [e, e', Q_add, Q_smul, Q_add, Q_star, h1]
  have c : star (-(1/2 : ℂ)) = -(1/2) := by simp
  rw [c]
  by_cases h : ν = μ
  · subst h; rw [Q_shift_self, star_star, add_comm (star _)]
  · rw [Q_shift_other h]

theorem Φ_diff (μ ν : Fin 4) (U : Config n) :
    Φ μ (wilsonDiff U ν) = (if ν = μ then (-1 : ℂ) else 1) • wilsonDiff (rcfg μ U) ν := by
  refine Φ_comm μ ?_ (by rw [Matrix.mul_smul, Matrix.smul_mul, liftSpin_diff_commute])
  have e : wilsonDiff U ν = (1/2 : ℂ) • shift U ν + (-(1/2 : ℂ)) • star (shift U ν) := by
    rw [wilsonDiff, smul_sub, neg_smul, sub_eq_add_neg]
  rw [e, Q_add, Q_smul, Q_smul, Q_star]
  have c : star (-(1/2 : ℂ)) = -(1/2) := by simp
  have c' : star (1/2 : ℂ) = 1/2 := by simp
  rw [c, c']
  by_cases h : ν = μ
  · subst h
    rw [Q_shift_self, star_star, if_pos rfl, wilsonDiff]; module
  · rw [Q_shift_other h, if_neg h, one_smul, wilsonDiff, smul_sub, neg_smul, sub_eq_add_neg]

theorem Φ_X (μ : Fin 4) (U : Config n) : Φ μ (wilsonX U) = wilsonX (rcfg μ U) := by
  rw [wilsonX, map_add, map_neg, Φ_one, map_sum, wilsonX]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_add, Φ_lap, Φ_mul, Φ_lift, Φ_diff, Γ_gamma]
  congr 1
  have l : liftSpin (n := n) ((if ν = μ then (-1 : ℂ) else 1) • gammaSpin ν) =
      (if ν = μ then (-1 : ℂ) else 1) • liftSpin (gammaSpin ν) := by
    ext i j; simp only [liftSpin, Matrix.smul_apply, smul_eq_mul]; split <;> simp
  rw [l, smul_mul_smul_comm]
  split <;> simp

theorem Φ_chir (μ : Fin 4) : Φ μ (chir (n := n)) = -chir := by
  rw [chir, Φ_lift, Γ_grade, liftSpin_neg]

theorem Φ_H (μ : Fin 4) (U : Config n) : Φ μ (wilsonH U) = -wilsonH (rcfg μ U) := by
  rw [wilsonH, Φ_mul, Φ_chir, Φ_X, neg_mul, wilsonH]

theorem Φ_polarity (μ : Fin 4) (H : Op n) : Φ μ (polarity H) = polarity (Φ μ H) := by
  have s : Φ μ (slack H) = slack (Φ μ H) := by
    have c : star (1/256 : ℂ) = 1/256 := by simp
    rw [slack, map_sub, Φ_smul, Φ_one, Φ_pow, slack, c]
  unfold polarity
  have c : star (1/16 : ℂ) = 1/16 := by simp
  rw [Φ_mul, Φ_smul, ContinuousLinearEquiv.map_tsum, c]
  simp only [Φ_smul, Φ_pow, s, Complex.star_def, Complex.conj_ofReal]

theorem polarity_neg (H : Op n) : polarity (-H) = -polarity H := by
  have s : slack (-H) = slack H := by unfold slack; rw [neg_sq]
  unfold polarity
  rw [s, smul_neg, neg_mul]

theorem Φ_massive (μ : Fin 4) (U : Config n) (m : ℝ) : Φ μ (massive U m) = massive (rcfg μ U) m := by
  have c : star (1/2 : ℂ) = 1/2 := by simp
  unfold massive overlap
  rw [map_add, Φ_smul, Φ_one, Φ_smul, Φ_smul, map_add, Φ_one, Φ_mul, Φ_chir, Φ_polarity, Φ_H, polarity_neg, neg_mul_neg, c]
  simp only [Complex.star_def, Complex.conj_ofReal]

/-! ## The matrix of the antilinear map on slots -/

/-- The site part as a matrix. -/
def siteMat (μ : Fin 4) : Op n := fun i j => if j = rslot μ i then rsgn μ i.1 else 0

/-- `ψ(x) ↦ C γ_μ ψ(r x)` with the sign of the seam. -/
def mirT (μ : Fin 4) : Op n := siteMat μ * liftSpin (Γ μ)

theorem siteMat_left (μ : Fin 4) (M : Op n) (i j : Slot n) : (siteMat μ * M : Op n) i j = rsgn μ i.1 * M (rslot μ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (rslot μ i)]
  · simp [siteMat]
  · intro k _ hk; simp [siteMat, hk]
  · simp

theorem siteMat_transpose (μ : Fin 4) : (siteMat (n := n) μ)ᵀ = siteMat μ := by
  ext i j
  simp only [Matrix.transpose_apply, siteMat]
  by_cases h : j = rslot μ i
  · rw [if_pos h, if_pos (by rw [h, rslot_rslot]), h]; exact rsgn_rsite μ i.1
  · rw [if_neg h, if_neg fun q => h (by rw [q, rslot_rslot])]

theorem Q_eq (μ : Fin 4) (M : Op n) : Q μ M = siteMat μ * M.map star * siteMat μ := by
  ext i j
  rw [Matrix.mul_assoc, siteMat_left, ← siteMat_transpose μ, Matrix.mul_apply, Finset.sum_eq_single (rslot μ j)]
  · rw [Q_apply, siteMat_transpose, siteMat, if_pos (rslot_rslot μ j).symm, Matrix.map_apply]
    change _ = _ * (_ * rsgn μ (rsite μ j.1))
    rw [rsgn_rsite]; ring
  · intro k _ hk
    rw [siteMat_transpose, siteMat, if_neg fun q => hk (by rw [q, rslot_rslot]), mul_zero]
  · simp

theorem siteMat_sq (μ : Fin 4) : siteMat (n := n) μ * siteMat μ = 1 := by
  ext i j
  rw [siteMat_left, siteMat, rslot_rslot, Matrix.one_apply]
  by_cases h : j = i
  · rw [if_pos h, if_pos h.symm]; change _ * rsgn μ (rsite μ i.1) = 1; rw [rsgn_rsite, rsgn_sq]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

/-- **The Majorana matrix of the reflected links.** -/
theorem majorana_rcfg (μ : Fin 4) (U : Config n) (m : ℝ) :
    majoranaMatrix (rcfg μ U) m = -((mirT μ)ᵀ * (majoranaMatrix U m).map star * mirT μ) := by
  have e : (mirT (n := n) μ)ᵀ * (majoranaMatrix U m).map star * mirT μ = liftSpin (Γ μ)ᵀ * Q μ (majoranaMatrix U m) * liftSpin (Γ μ) := by
    rw [Q_eq, mirT, Matrix.transpose_mul, siteMat_transpose, liftSpin_transpose]
    simp only [Matrix.mul_assoc]
  rw [e]
  unfold majoranaMatrix
  rw [Q_mul, charge, Q_lift]
  have f : Q μ (massive U m) = liftSpin (Γ μ) * massive (rcfg μ U) m * liftSpin ((Γ μ).map star) := by
    rw [← Φ_massive, Φ_apply]
    calc _ = (liftSpin (Γ μ) * liftSpin ((Γ μ).map star)) * Q μ (massive U m) * (liftSpin (Γ μ) * liftSpin ((Γ μ).map star)) := by
          rw [lift_right, one_mul, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [f]
  have g : liftSpin (n := n) (Γ μ)ᵀ * (liftSpin (chargeSpin.map star) * (liftSpin (Γ μ) * massive (rcfg μ U) m *
      liftSpin ((Γ μ).map star))) * liftSpin (Γ μ) =
      (liftSpin (Γ μ)ᵀ * liftSpin (chargeSpin.map star) * liftSpin (Γ μ)) * massive (rcfg μ U) m *
        (liftSpin ((Γ μ).map star) * liftSpin (Γ μ)) := by simp only [Matrix.mul_assoc]
  rw [g, lift_left, mul_one, liftSpin_mul, liftSpin_mul, Γ_charge, liftSpin_neg, neg_mul, neg_neg]

end XuGap.Su2Construction.Torus
