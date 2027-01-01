import Su2Thermal.Reading

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TorusMove.lean at c57c87469. -/
section
open Thermal.ActualFiniteSU2OverlapU01 Thermal.ActualMicroscopicRowsU01
open scoped Matrix BigOperators
open MeasureTheory
noncomputable section
namespace Thermal.Su2Construction.Torus
set_option maxHeartbeats 1500000
variable {n : Shape}

theorem advance_retreat (x : Site n) (μ : Fin 4) : advance (retreat x μ) μ = x := by
  fin_cases μ <;> simp [advance, retreat]

theorem retreat_advance (x : Site n) (μ : Fin 4) : retreat (advance x μ) μ = x := by
  fin_cases μ <;> simp [advance, retreat]

structure Move (n : Shape) where
  site : Site n ≃ Site n
  step : ∀ x μ, site (advance x μ) = advance (site x) μ
  sgn : Site n → ℂ
  sgn_sq : ∀ x, sgn x * sgn x = 1
  sgn_star : ∀ x, star (sgn x) = sgn x
  seam : ∀ x μ, spinSeam (site x) μ = sgn x * sgn (advance x μ) * spinSeam x μ

namespace Move
variable (τ : Move n)

theorem back (x : Site n) (μ : Fin 4) : τ.site (retreat x μ) = retreat (τ.site x) μ := by
  rw [← retreat_advance (τ.site (retreat x μ)) μ, ← τ.step, advance_retreat]

def slot : Slot n ≃ Slot n := Equiv.prodCongr τ.site (Equiv.refl _)

def cfg (U : Config n) : Config n := fun l => U (τ.site l.1, l.2)

def conj : Op n ≃L[ℂ] Op n where
  toFun M := fun i j => τ.sgn i.1 * τ.sgn j.1 * M (τ.slot i) (τ.slot j)
  invFun M := fun i j => τ.sgn (τ.slot.symm i).1 * τ.sgn (τ.slot.symm j).1 * M (τ.slot.symm i) (τ.slot.symm j)
  map_add' M M' := by ext i j; simp [mul_add]
  map_smul' c M := by ext i j; simp; ring
  left_inv M := by
    ext i j
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    linear_combination (τ.sgn (τ.slot.symm j).1 * τ.sgn (τ.slot.symm j).1 * M i j) * τ.sgn_sq (τ.slot.symm i).1 +
      M i j * τ.sgn_sq (τ.slot.symm j).1
  right_inv M := by
    ext i j
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    linear_combination (τ.sgn j.1 * τ.sgn j.1 * M i j) * τ.sgn_sq i.1 + M i j * τ.sgn_sq j.1
  continuous_toFun := by
    refine continuous_matrix fun i j => ?_
    exact continuous_const.mul (continuous_apply_apply _ _)
  continuous_invFun := by
    refine continuous_matrix fun i j => ?_
    exact continuous_const.mul (continuous_apply_apply _ _)

theorem conj_apply (M : Op n) (i j : Slot n) : τ.conj M i j = τ.sgn i.1 * τ.sgn j.1 * M (τ.slot i) (τ.slot j) := rfl

theorem conj_mul (M M' : Op n) : τ.conj (M * M') = τ.conj M * τ.conj M' := by
  ext i j
  rw [conj_apply, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp τ.slot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conj_apply, conj_apply]
  linear_combination (-(τ.sgn i.1 * τ.sgn j.1 * M (τ.slot i) (τ.slot k) * M' (τ.slot k) (τ.slot j))) * τ.sgn_sq k.1

theorem conj_star (M : Op n) : τ.conj (star M) = star (τ.conj M) := by
  ext i j
  rw [Matrix.star_apply, conj_apply, conj_apply, Matrix.star_apply, star_mul', star_mul', τ.sgn_star, τ.sgn_star]
  ring

theorem conj_liftSpin (S : Matrix (Fin 4) (Fin 4) ℂ) : τ.conj (liftSpin S) = liftSpin S := by
  ext i j
  rw [conj_apply]
  simp only [liftSpin, slot, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, EmbeddingLike.apply_eq_iff_eq]
  by_cases h : i.1 = j.1
  · rw [h, τ.sgn_sq, one_mul]
  · simp [h]

theorem conj_one : τ.conj (1 : Op n) = 1 := by
  ext i j
  rw [conj_apply]
  by_cases h : i = j
  · subst h; simp [τ.sgn_sq]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (τ.slot.injective.ne h), mul_zero]

theorem conj_pow (M : Op n) (k : ℕ) : τ.conj (M ^ k) = τ.conj M ^ k := by
  induction k with
  | zero => simp [conj_one]
  | succ k ih => rw [pow_succ, conj_mul, ih, pow_succ]

theorem conj_shift (U : Config n) (μ : Fin 4) : τ.conj (shift U μ) = shift (τ.cfg U) μ := by
  ext i j
  rw [conj_apply]
  simp only [shift, slot, cfg, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, ← τ.step,
    EmbeddingLike.apply_eq_iff_eq]
  by_cases h : j.1 = advance i.1 μ
  · by_cases h' : i.2.1 = j.2.1
    · simp only [h, h', and_self, if_true]
      rw [τ.seam]
      linear_combination (spinSeam i.1 μ * (adjColor (U (τ.site i.1, μ)) i.2.2 j.2.2 : ℂ)) *
        (τ.sgn (advance i.1 μ) * τ.sgn (advance i.1 μ) * τ.sgn_sq i.1 + τ.sgn_sq (advance i.1 μ))
    · simp [h']
  · simp [h]

theorem conj_lap (U : Config n) (μ : Fin 4) : τ.conj (wilsonLap U μ) = wilsonLap (τ.cfg U) μ := by
  simp only [wilsonLap, map_sub, map_smul, map_add, conj_star, conj_shift, conj_one]

theorem conj_diff (U : Config n) (μ : Fin 4) : τ.conj (wilsonDiff U μ) = wilsonDiff (τ.cfg U) μ := by
  simp only [wilsonDiff, map_sub, map_smul, conj_star, conj_shift]

theorem conj_H (U : Config n) : τ.conj (wilsonH U) = wilsonH (τ.cfg U) := by
  simp only [wilsonH, wilsonX, chir, conj_mul, conj_liftSpin, map_add, map_neg, conj_one, map_sum, conj_lap, conj_diff]

theorem conj_slack (H : Op n) : τ.conj (slack H) = slack (τ.conj H) := by
  simp only [slack, map_sub, map_smul, conj_one, conj_pow]

theorem conj_polarity (H : Op n) : τ.conj (polarity H) = polarity (τ.conj H) := by
  unfold polarity
  rw [conj_mul, map_smul, ContinuousLinearEquiv.map_tsum]
  simp only [map_smul, conj_pow, conj_slack]

theorem conj_majorana (U : Config n) (m : ℝ) : τ.conj (majoranaMatrix U m) = majoranaMatrix (τ.cfg U) m := by
  simp only [majoranaMatrix, charge, massive, overlap, chir, conj_mul, conj_liftSpin, map_add, map_smul, conj_one,
    conj_polarity, conj_H]

theorem majorana_slot (U : Config n) (m : ℝ) (i j : Slot n) :
    majoranaMatrix U m (τ.slot i) (τ.slot j) = τ.sgn i.1 * τ.sgn j.1 * majoranaMatrix (τ.cfg U) m i j := by
  rw [← conj_majorana, conj_apply]
  linear_combination (-(τ.sgn j.1 * τ.sgn j.1 * majoranaMatrix U m (τ.slot i) (τ.slot j))) * τ.sgn_sq i.1 -
    majoranaMatrix U m (τ.slot i) (τ.slot j) * τ.sgn_sq j.1

theorem plaquette_cfg (U : Config n) (x : Site n) (μ ν : Fin 4) :
    plaquette (τ.cfg U) x μ ν = plaquette U (τ.site x) μ ν := by
  simp only [plaquette, cfg, τ.step]

theorem density_cfg (β : ℝ) (U : Config n) : gaugeDensity β (τ.cfg U) = gaugeDensity β U := by
  unfold gaugeDensity
  simp only [plaquette_cfg]
  exact Equiv.prod_comp τ.site fun x => ∏ μ : Fin 4, ∏ ν : Fin 4, if μ < ν then plaquetteWeight β (plaquette U x μ ν) else 1

def links : Link n ≃ Link n := Equiv.prodCongr τ.site (Equiv.refl _)

theorem integral_links (e : Link n ≃ Link n) (F : Config n → ℂ) :
    ∫ U, F (fun l => U (e l)) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n := by
  have h := measurePreserving_piCongrLeft (fun _ : Link n => gaugeHaar) e.symm
  have h' := h.integral_comp' (g := F)
  rw [linkMeasure, ← h']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg F ?_)
  funext l
  rw [MeasurableEquiv.coe_piCongrLeft]
  have := Equiv.piCongrLeft_apply_apply (fun _ : Link n => SU2) e.symm U (e l)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

theorem integral_cfg (F : Config n → ℂ) : ∫ U, F (τ.cfg U) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n :=
  integral_links τ.links F

end Move
end Thermal.Su2Construction.Torus
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TorusShift.lean at c57c87469. -/
section
open Thermal.ActualFiniteSU2OverlapU01
noncomputable section
namespace Thermal.Su2Construction.Torus
set_option maxHeartbeats 1500000
variable {n : Shape}

def shiftSite (d : Fin 4 → ℤ) : Site n ≃ Site n :=
  Equiv.prodCongr (Equiv.addRight (cls n.space (d 0))) (Equiv.prodCongr (Equiv.addRight (cls n.space (d 1)))
    (Equiv.prodCongr (Equiv.addRight (cls n.space (d 2))) (Equiv.addRight (cls n.time (d 3)))))

theorem coord_shift (d : Fin 4 → ℤ) (x : Site n) (μ : Fin 4) : coord (shiftSite d x) μ = coord x μ + cls (axis n μ) (d μ) := by
  fin_cases μ <;> rfl

theorem coord_advance (x : Site n) (μ ν : Fin 4) : coord (advance x μ) ν = if ν = μ then coord x ν + 1 else coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp [coord, advance]

theorem site_ext {x y : Site n} (h : ∀ μ, coord x μ = coord y μ) : x = y :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

def translate (d : Fin 4 → ℤ) : Move n where
  site := shiftSite d
  step x μ := site_ext fun ν => by
    simp only [coord_shift, coord_advance]
    split <;> simp [add_right_comm]
  sgn x := ∏ μ, turnSign (axis n μ) (d μ) (coord x μ)
  sgn_sq x := by rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun μ _ => turnSign_sq _ _
  sgn_star x := by rw [star_prod]; exact Finset.prod_congr rfl fun μ _ => turnSign_star _ _
  seam x μ := by
    have h := axisSeam_add (d μ) (coord x μ)
    change axisSeam (coord (shiftSite d x) μ) = _ * axisSeam (coord x μ)
    rw [coord_shift, h, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ μ),
      Finset.prod_eq_one, mul_one, coord_advance, if_pos rfl]
    intro ν hν
    rw [coord_advance, if_neg (Finset.ne_of_mem_erase hν), turnSign_sq]

theorem translate_sgn (d : Fin 4 → ℤ) (x : Site n) : (translate d).sgn x = ∏ μ, turnSign (axis n μ) (d μ) (coord x μ) := rfl

end Thermal.Su2Construction.Torus
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TorusHaar.lean at c57c87469. -/
section
open Thermal.ActualFiniteSU2OverlapU01
open MeasureTheory
noncomputable section
namespace Thermal.Su2Construction.Torus
set_option maxHeartbeats 1500000
open Thermal.ActualU1GaugeAdmissionU01 (fund_inv fund_mul)
variable {n : Shape}

def plaq (U : Config n) (x : Site n) (μ ν : Fin 4) : SU2 :=
  U (x, μ) * U (advance x μ, ν) * (U (advance x ν, μ))⁻¹ * (U (x, ν))⁻¹

theorem plaquette_eq (U : Config n) (x : Site n) (μ ν : Fin 4) : plaquette U x μ ν = fundamental (plaq U x μ ν) := by
  simp only [plaquette, plaq, fund_mul, fund_inv]

theorem plaq_swap (U : Config n) (x : Site n) (μ ν : Fin 4) : plaq U x ν μ = (plaq U x μ ν)⁻¹ := by
  simp only [plaq]; group

theorem integral_flip (μ : Fin 4) (F : Config n → ℂ) :
    ∫ U, F (fun l => if l.2 = μ then (U l)⁻¹ else U l) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n := by
  let e : Link n → SU2 ≃ᵐ SU2 := fun l => if l.2 = μ then MeasurableEquiv.inv SU2 else MeasurableEquiv.refl SU2
  have h : MeasurePreserving (MeasurableEquiv.piCongrRight e) (linkMeasure n) (linkMeasure n) := by
    refine measurePreserving_pi _ _ fun l => ?_
    simp only [e]
    split
    · exact Measure.measurePreserving_inv gaugeHaar
    · exact MeasurePreserving.id _
  rw [← h.integral_comp' (g := F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg F ?_)
  funext l
  change _ = e l (U l)
  simp only [e]
  split <;> rfl

end Thermal.Su2Construction.Torus
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TorusMirror.lean at c57c87469. -/
section
open Thermal.ActualFiniteSU2OverlapU01 Thermal.ActualMicroscopicRowsU01
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace Thermal.Su2Construction.Torus
set_option maxHeartbeats 1500000
variable {n : Shape}

def rsite (μ : Fin 4) (x : Site n) : Site n :=
  (if μ = 0 then -x.1 else x.1, if μ = 1 then -x.2.1 else x.2.1, if μ = 2 then -x.2.2.1 else x.2.2.1,
    if μ = 3 then -x.2.2.2 else x.2.2.2)

theorem coord_rsite (μ : Fin 4) (x : Site n) (ν : Fin 4) : coord (rsite μ x) ν = if ν = μ then -coord x ν else coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp [coord, rsite]

theorem rsite_rsite (μ : Fin 4) (x : Site n) : rsite μ (rsite μ x) = x := by
  fin_cases μ <;> simp [rsite]

theorem rsite_step {μ ν : Fin 4} (h : ν ≠ μ) (x : Site n) : rsite μ (advance x ν) = advance (rsite μ x) ν := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl h | simp [rsite, advance]

theorem rsite_step_self (μ : Fin 4) (x : Site n) : rsite μ (advance x μ) = retreat (rsite μ x) μ := by
  fin_cases μ <;> simp [rsite, advance, retreat] <;> abel

theorem rsite_back_self (μ : Fin 4) (x : Site n) : rsite μ (retreat x μ) = advance (rsite μ x) μ := by
  fin_cases μ <;> simp [rsite, advance, retreat, neg_add_eq_sub]

def rsgn (μ : Fin 4) (x : Site n) : ℂ := if (coord x μ).val = 0 then -1 else 1

theorem rsgn_sq (μ : Fin 4) (x : Site n) : rsgn μ x * rsgn μ x = 1 := by unfold rsgn; split <;> simp

theorem rsgn_star (μ : Fin 4) (x : Site n) : star (rsgn μ x) = rsgn μ x := by unfold rsgn; split <;> simp

theorem rsgn_rsite (μ : Fin 4) (x : Site n) : rsgn μ (rsite μ x) = rsgn μ x := by
  unfold rsgn; rw [coord_rsite, if_pos rfl]; simp only [neg_val_zero]

theorem coord_step (x : Site n) (μ ν : Fin 4) : coord (advance x μ) ν = if ν = μ then coord x ν + 1 else coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp [coord, advance]

theorem coord_retreat (x : Site n) (μ ν : Fin 4) : coord (retreat x μ) ν = if ν = μ then coord x ν - 1 else coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp [coord, retreat]

theorem seam_other {μ ν : Fin 4} (h : ν ≠ μ) (x : Site n) :
    spinSeam (rsite μ x) ν = rsgn μ x * rsgn μ (advance x ν) * spinSeam x ν := by
  have h1 : rsgn μ (advance x ν) = rsgn μ x := by unfold rsgn; rw [coord_step, if_neg h.symm]
  rw [h1, rsgn_sq, one_mul]
  unfold spinSeam; rw [coord_rsite, if_neg h]

theorem seam_self (μ : Fin 4) (x : Site n) :
    spinSeam (retreat (rsite μ x) μ) μ = rsgn μ x * rsgn μ (advance x μ) * spinSeam x μ := by
  have e : coord (retreat (rsite μ x) μ) μ = -coord x μ - 1 := by rw [coord_retreat, if_pos rfl, coord_rsite, if_pos rfl]
  have e' : coord (advance x μ) μ = coord x μ + 1 := by rw [coord_step, if_pos rfl]
  unfold spinSeam rsgn
  rw [e, e']
  simp only [last_iff, sub_add_cancel, neg_val_zero]
  split <;> split <;> simp

def rcfg (μ : Fin 4) (U : Config n) : Config n := fun l =>
  if l.2 = μ then (U (retreat (rsite μ l.1) μ, μ))⁻¹ else U (rsite μ l.1, l.2)

theorem rcfg_self (μ : Fin 4) (U : Config n) (x : Site n) : rcfg μ U (x, μ) = (U (retreat (rsite μ x) μ, μ))⁻¹ := if_pos rfl

theorem rcfg_other {μ ν : Fin 4} (h : ν ≠ μ) (U : Config n) (x : Site n) : rcfg μ U (x, ν) = U (rsite μ x, ν) := if_neg h

theorem rcfg_rcfg (μ : Fin 4) (U : Config n) : rcfg μ (rcfg μ U) = U := by
  funext ⟨x, ν⟩
  by_cases h : ν = μ
  · subst h
    rw [rcfg_self, rcfg_self, inv_inv, rsite_back_self, rsite_rsite, retreat_advance]
  · rw [rcfg_other h, rcfg_other h, rsite_rsite]

def rslot (μ : Fin 4) (i : Slot n) : Slot n := (rsite μ i.1, i.2)

theorem rslot_rslot (μ : Fin 4) (i : Slot n) : rslot μ (rslot μ i) = i := by simp [rslot, rsite_rsite]

def rslotE (μ : Fin 4) : Slot n ≃ Slot n := ⟨rslot μ, rslot μ, rslot_rslot μ, rslot_rslot μ⟩

theorem rsite_inj {μ : Fin 4} {x y : Site n} : rsite μ x = rsite μ y ↔ x = y :=
  ⟨fun h => by rw [← rsite_rsite μ x, h, rsite_rsite], fun h => by rw [h]⟩

def Q (μ : Fin 4) (M : Op n) : Op n := fun i j => rsgn μ i.1 * rsgn μ j.1 * star (M (rslot μ i) (rslot μ j))

theorem Q_apply (μ : Fin 4) (M : Op n) (i j : Slot n) :
    Q μ M i j = rsgn μ i.1 * rsgn μ j.1 * star (M (rslot μ i) (rslot μ j)) := rfl

theorem Q_Q (μ : Fin 4) (M : Op n) : Q μ (Q μ M) = M := by
  ext i j
  simp only [Q_apply, star_mul', star_star, rsgn_star, rslot_rslot]
  change rsgn μ i.1 * rsgn μ j.1 * (rsgn μ (rsite μ i.1) * rsgn μ (rsite μ j.1) * M i j) = M i j
  rw [rsgn_rsite, rsgn_rsite]
  linear_combination (rsgn μ j.1 * rsgn μ j.1 * M i j) * rsgn_sq μ i.1 + M i j * rsgn_sq μ j.1

theorem Q_mul (μ : Fin 4) (M M' : Op n) : Q μ (M * M') = Q μ M * Q μ M' := by
  ext i j
  rw [Q_apply, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (rslotE μ), star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Q_apply, Q_apply, star_mul']
  change _ * (star (M _ (rslot μ k)) * star (M' (rslot μ k) _)) = _
  linear_combination (-(rsgn μ i.1 * rsgn μ j.1 * star (M (rslot μ i) (rslot μ k)) * star (M' (rslot μ k) (rslot μ j)))) *
    rsgn_sq μ k.1

theorem Q_star (μ : Fin 4) (M : Op n) : Q μ (star M) = star (Q μ M) := by
  ext i j
  rw [Matrix.star_apply, Q_apply, Q_apply, Matrix.star_apply, star_mul', star_mul', rsgn_star, rsgn_star]
  ring

theorem Q_add (μ : Fin 4) (M M' : Op n) : Q μ (M + M') = Q μ M + Q μ M' := by
  ext i j; simp only [Q_apply, Matrix.add_apply, star_add]; ring

theorem Q_smul (μ : Fin 4) (c : ℂ) (M : Op n) : Q μ (c • M) = star c • Q μ M := by
  ext i j; simp only [Q_apply, Matrix.smul_apply, smul_eq_mul, star_mul']; ring

theorem Q_lift (μ : Fin 4) (S : Matrix (Fin 4) (Fin 4) ℂ) : Q μ (liftSpin (n := n) S) = liftSpin (S.map star) := by
  ext i j
  rw [Q_apply]
  simp only [liftSpin, rslot, rsite_inj, Matrix.map_apply]
  by_cases h : i.1 = j.1
  · rw [h, rsgn_sq, one_mul]; simp only [true_and]; split <;> simp
  · simp [h]

theorem Q_shift_other {μ ν : Fin 4} (h : ν ≠ μ) (U : Config n) : Q μ (shift U ν) = shift (rcfg μ U) ν := by
  ext i j
  rw [Q_apply]
  simp only [shift, rslot, ← rsite_step h, rsite_inj, rcfg_other h]
  by_cases h1 : j.1 = advance i.1 ν
  · by_cases h2 : i.2.1 = j.2.1
    · simp only [h1, h2, and_self, if_true]
      rw [seam_other h, star_mul', star_mul', star_mul', rsgn_star, rsgn_star]
      have s : star (spinSeam i.1 ν) = spinSeam i.1 ν := by unfold spinSeam; split <;> simp
      rw [s, Complex.star_def, Complex.conj_ofReal]
      linear_combination (spinSeam i.1 ν * (adjColor (U (rsite μ i.1, ν)) i.2.2 j.2.2 : ℂ)) *
        (rsgn μ (advance i.1 ν) * rsgn μ (advance i.1 ν) * rsgn_sq μ i.1 + rsgn_sq μ (advance i.1 ν))
    · simp [h2]
  · simp [h1]

theorem Q_shift_self (μ : Fin 4) (U : Config n) : Q μ (shift U μ) = star (shift (rcfg μ U) μ) := by
  ext i j
  rw [Q_apply, Matrix.star_apply]
  simp only [shift, rslot, rcfg_self]
  have k : rsite μ j.1 = advance (rsite μ i.1) μ ↔ i.1 = advance j.1 μ := by
    rw [← rsite_back_self, rsite_inj]
    constructor
    · intro q; rw [q, advance_retreat]
    · intro q; rw [q, retreat_advance]
  by_cases h1 : i.1 = advance j.1 μ
  · by_cases h2 : i.2.1 = j.2.1
    · rw [if_pos ⟨k.2 h1, h2⟩, if_pos ⟨h1, h2.symm⟩, adj_inv]
      have e : rsite μ i.1 = retreat (rsite μ j.1) μ := by rw [h1, rsite_step_self]
      rw [e, seam_self, ← h1]
      have s : star (spinSeam j.1 μ) = spinSeam j.1 μ := by unfold spinSeam; split <;> simp
      simp only [star_mul', rsgn_star, s, Complex.star_def, Complex.conj_ofReal]
      linear_combination (spinSeam j.1 μ * (adjColor (U (retreat (rsite μ j.1) μ, μ)) i.2.2 j.2.2 : ℂ)) *
        (rsgn μ j.1 * rsgn μ j.1 * rsgn_sq μ i.1 + rsgn_sq μ j.1)
    · rw [if_neg fun q => h2 q.2, if_neg fun q => h2 q.2.symm]; simp
  · rw [if_neg fun q => h1 (k.1 q.1), if_neg fun q => h1 q.1]; simp

end Thermal.Su2Construction.Torus
end
end
