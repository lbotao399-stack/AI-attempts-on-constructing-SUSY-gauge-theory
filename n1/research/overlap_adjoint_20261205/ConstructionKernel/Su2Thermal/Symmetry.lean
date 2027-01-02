import Su2Thermal.Moves

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TorusOperator.lean at c57c87469. -/
section
open Thermal.ActualFiniteSU2OverlapU01 Thermal.ActualMicroscopicRowsU01
open Thermal.ActualU1WilsonFrameU01 Thermal.ActualU2SpinReality
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace Thermal.Su2Construction.Torus
set_option maxHeartbeats 1500000
export XuGap.Su2Construction.Torus (weight_inv weight_conj Γ Γ_left Γ_right Γ_gamma Γ_grade Γ_charge
  orderedWord_star orderedWord_neg orderedWord_rev sign_rev)
namespace Symmetry
export XuGap.Su2Construction.Torus.Symmetry (spin_inv spin_table spinTable)
end Symmetry
variable {n : Shape}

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

def siteMat (μ : Fin 4) : Op n := fun i j => if j = rslot μ i then rsgn μ i.1 else 0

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

end Thermal.Su2Construction.Torus
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TorusMeasure.lean at c57c87469. -/
section
open Thermal.ActualFiniteSU2OverlapU01 Thermal.ActualMicroscopicRowsU01
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory
noncomputable section
namespace Thermal.Su2Construction.Torus
set_option maxHeartbeats 1500000
variable {n : Shape}

theorem plaq_other {μ ρ σ : Fin 4} (h : ρ ≠ μ) (h' : σ ≠ μ) (U : Config n) (x : Site n) :
    plaq (rcfg μ U) x ρ σ = plaq U (rsite μ x) ρ σ := by
  simp only [plaq, rcfg_other h, rcfg_other h', rsite_step h, rsite_step h']

theorem step_comm (x : Site n) (μ ν : Fin 4) : advance (advance x μ) ν = advance (advance x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> simp [advance]

theorem retreat_step {μ ν : Fin 4} (x : Site n) : advance (retreat x μ) ν = retreat (advance x ν) μ := by
  rw [← retreat_advance (advance (retreat x μ) ν) μ, step_comm, advance_retreat]

theorem plaq_self {μ σ : Fin 4} (h : σ ≠ μ) (U : Config n) (x : Site n) :
    plaq (rcfg μ U) x μ σ = (U (retreat (rsite μ x) μ, μ))⁻¹ * (plaq U (retreat (rsite μ x) μ) μ σ)⁻¹ *
      (U (retreat (rsite μ x) μ, μ))⁻¹⁻¹ := by
  simp only [plaq, rcfg_self, rcfg_other h, rsite_step h, rsite_step_self, ← retreat_step, advance_retreat]
  group

def planeWeight (β : ℝ) (U : Config n) (ρ σ : Fin 4) : ℝ := ∏ x : Site n, plaquetteWeight β (fundamental (plaq U x ρ σ))

def rsiteE (μ : Fin 4) : Site n ≃ Site n := ⟨rsite μ, rsite μ, rsite_rsite μ, rsite_rsite μ⟩

def backE (μ : Fin 4) : Site n ≃ Site n :=
  ⟨fun x => retreat x μ, fun x => advance x μ, fun x => advance_retreat x μ, fun x => retreat_advance x μ⟩

theorem plane_self {μ σ : Fin 4} (h : σ ≠ μ) (β : ℝ) (U : Config n) :
    planeWeight β (rcfg μ U) μ σ = planeWeight β U μ σ := by
  unfold planeWeight
  simp only [plaq_self h, weight_conj, weight_inv]
  exact Equiv.prod_comp ((rsiteE μ).trans (backE μ)) fun x => plaquetteWeight β (fundamental (plaq U x μ σ))

theorem plane_swap (β : ℝ) (U : Config n) (ρ σ : Fin 4) : planeWeight β U σ ρ = planeWeight β U ρ σ := by
  unfold planeWeight
  exact Finset.prod_congr rfl fun x _ => by rw [plaq_swap, weight_inv]

theorem plane_rcfg {ρ σ : Fin 4} (hne : ρ ≠ σ) (μ : Fin 4) (β : ℝ) (U : Config n) :
    planeWeight β (rcfg μ U) ρ σ = planeWeight β U ρ σ := by
  by_cases h : ρ = μ
  · subst h; exact plane_self hne.symm β U
  by_cases h' : σ = μ
  · subst h'; rw [plane_swap, plane_self h, plane_swap]
  · unfold planeWeight
    simp only [plaq_other h h']
    exact Equiv.prod_comp (rsiteE μ) fun x => plaquetteWeight β (fundamental (plaq U x ρ σ))

theorem density_eq (β : ℝ) (U : Config n) :
    gaugeDensity β U = ∏ ρ : Fin 4, ∏ σ : Fin 4, if ρ < σ then planeWeight β U ρ σ else 1 := by
  unfold gaugeDensity planeWeight
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun σ _ => ?_
  by_cases h : ρ < σ
  · simp only [if_pos h, plaquette_eq]
  · simp only [if_neg h, Finset.prod_const_one]

theorem density_rcfg (μ : Fin 4) (β : ℝ) (U : Config n) : gaugeDensity β (rcfg μ U) = gaugeDensity β U := by
  rw [density_eq, density_eq]
  refine Finset.prod_congr rfl fun ρ _ => Finset.prod_congr rfl fun σ _ => ?_
  by_cases h : ρ < σ
  · simp only [if_pos h, plane_rcfg h.ne]
  · simp only [if_neg h]

def rlink (μ : Fin 4) : Link n ≃ Link n where
  toFun l := if l.2 = μ then (retreat (rsite μ l.1) μ, l.2) else (rsite μ l.1, l.2)
  invFun l := if l.2 = μ then (retreat (rsite μ l.1) μ, l.2) else (rsite μ l.1, l.2)
  left_inv l := by
    by_cases h : l.2 = μ
    · simp only [h, if_true, rsite_back_self, rsite_rsite, retreat_advance]; rw [← h]
    · simp [h, rsite_rsite]
  right_inv l := by
    by_cases h : l.2 = μ
    · simp only [h, if_true, rsite_back_self, rsite_rsite, retreat_advance]; rw [← h]
    · simp [h, rsite_rsite]

theorem integral_rcfg (μ : Fin 4) (F : Config n → ℂ) :
    ∫ U, F (rcfg μ U) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n := by
  rw [← integral_flip μ F, ← Move.integral_links (rlink μ) fun U => F fun l => if l.2 = μ then (U l)⁻¹ else U l]
  congr 1
  funext U
  congr 1
  funext l
  by_cases h : l.2 = μ
  · simp only [rcfg, rlink, Equiv.coe_fn_mk, h, if_true]
  · simp only [rcfg, rlink, Equiv.coe_fn_mk, h, if_false]

end Thermal.Su2Construction.Torus
end
end
