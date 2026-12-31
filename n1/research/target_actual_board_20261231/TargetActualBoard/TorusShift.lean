import Paper.Target
import Paper.Grassmann
import Paper.Step03
import TargetCellBounds.Torus
import TargetProductReadings.FineLaw

/-! # Exact torus shift covariance of `Paper.latticeIntegral` and `Paper.expectation`

Establishes exact `ℤ⁴` (`Index`) torus shift covariance directly on the literal `Paper.Target`
lattice functional (`Paper.latticeIntegral` and `Paper.expectation`), with its exact doubled
fine gauge lattice (`GaugeField (N*2)`), Wilson weight + cutoff, antiperiodic overlap seam
(`Paper.opposite N`), and determinant-one Grassmann change of variables. -/

set_option autoImplicit false
noncomputable section

namespace TargetActualBoard
open Paper Matrix MeasureTheory TargetReconstruction.Cells TargetReconstruction.UniformOrder
open scoped BigOperators Matrix.Norms.L2Operator

variable {N : ℕ+}

/-- Site translation `x ↦ x + d` on the coarse torus `Paper.Lattice N`. -/
def siteTranslation (d : Paper.Lattice N) : Paper.Lattice N ≃ Paper.Lattice N where
  toFun x := x + d
  invFun x := x - d
  left_inv x := add_sub_cancel_right x d
  right_inv x := sub_add_cancel x d

/-- Link translation on `Paper.Lattice N × Fin 4`. -/
def linkTranslation (d : Paper.Lattice N) : (Paper.Lattice N × Fin 4) ≃ (Paper.Lattice N × Fin 4) :=
  Equiv.prodCongr (siteTranslation d) (Equiv.refl _)

/-- Gauge-field translation `U(x, i) ↦ U(x + d, i)`. -/
def translateGauge (d : Paper.Lattice N) (U : GaugeField N) : GaugeField N :=
  fun e => U (e.1 + d, e.2)

@[simp] theorem translateGauge_apply (d : Paper.Lattice N) (U : GaugeField N)
    (x : Paper.Lattice N) (i : Fin 4) :
    translateGauge d U (x, i) = U (x + d, i) := rfl

theorem translateGauge_comp (d₁ d₂ : Paper.Lattice N) (U : GaugeField N) :
    translateGauge d₁ (translateGauge d₂ U) = translateGauge (d₁ + d₂) U := by
  funext ⟨x, i⟩
  simp only [translateGauge_apply, add_assoc]

@[simp] theorem translateGauge_zero (U : GaugeField N) :
    translateGauge (0 : Paper.Lattice N) U = U := by
  funext ⟨x, i⟩
  simp [translateGauge_apply]

/-- Product Haar measure on `GaugeField N` is invariant under every torus translation. -/
theorem translateGauge_preserving (d : Paper.Lattice N) :
    MeasurePreserving (translateGauge d) (gaugeMeasure N) (gaugeMeasure N) := by
  classical
  have hp := measurePreserving_piCongrLeft (α := fun _ : Paper.Lattice N × Fin 4 => SU2)
    (fun _ => haar) (linkTranslation d).symm
  convert hp using 1
  · funext U ⟨x, i⟩
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp [linkTranslation, siteTranslation, translateGauge]
  all_goals rfl

theorem integral_translateGauge (d : Paper.Lattice N) (G : GaugeField N → ℂ) :
    (∫ U, G (translateGauge d U) ∂gaugeMeasure N) = ∫ U, G U ∂gaugeMeasure N := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Paper.Lattice N × Fin 4 => SU2)
    (linkTranslation d).symm
  have he : ⇑e = translateGauge d := by
    funext U ⟨x, i⟩
    rw [show ⇑e = ⇑((linkTranslation d).symm.piCongrLeft (fun _ => SU2)) from rfl,
      Equiv.piCongrLeft_apply]
    simp [linkTranslation, siteTranslation, translateGauge]
  have hpres : MeasurePreserving e (gaugeMeasure N) (gaugeMeasure N) := by
    rw [he]
    exact translateGauge_preserving d
  rw [← he]
  exact hpres.integral_comp' G

theorem plaquette_translate (d : Paper.Lattice N) (U : GaugeField N)
    (x : Paper.Lattice N) (i j : Fin 4) :
    plaquette (translateGauge d U) x i j = plaquette U (x + d) i j := by
  unfold plaquette
  simp only [translateGauge_apply]
  rw [add_right_comm x (unitStep i) d, add_right_comm x (unitStep j) d]

/-- Exact invariance of the literal Wilson weight + cutoff under all torus translations. -/
theorem wilsonWeight_translate (d : Paper.Lattice N) (U : GaugeField N) (β : ℝ) (c : SU2 → ℝ) :
    wilsonWeight β c (translateGauge d U) = wilsonWeight β c U := by
  classical
  unfold wilsonWeight
  let e := Equiv.prodCongr (siteTranslation d) (Equiv.refl (Fin 4 × Fin 4))
  let F : Paper.Lattice N × Fin 4 × Fin 4 → ℝ := fun p => if p.2.1 < p.2.2 then
    Real.exp (β / 2 * (trace (plaquette U p.1 p.2.1 p.2.2).val).re) *
      c (plaquette U p.1 p.2.1 p.2.2) else 1
  calc
    _ = ∏ p, F (e p) := by
      apply Finset.prod_congr rfl
      intro p _
      change _ = if p.2.1 < p.2.2 then
        Real.exp (β / 2 * (trace (plaquette U (p.1 + d) p.2.1 p.2.2).val).re) *
          c (plaquette U (p.1 + d) p.2.1 p.2.2) else 1
      rw [plaquette_translate]
    _ = ∏ p, F p := Equiv.prod_comp e F
    _ = _ := rfl

/-- The doubled-lattice displacement corresponding to a coarse displacement `d`. -/
def fineDisplacement (d : Paper.Lattice N) : Paper.Lattice (N * 2) :=
  fun i => ((2 * (d i).val : ℕ) : ZMod (N * 2 : ℕ+).val)

theorem fineSite_translate (x d : Paper.Lattice N) :
    fineSite (x + d) = fineSite x + fineDisplacement d := by
  funext i
  simp only [fineSite, fineDisplacement, Pi.add_apply, ZMod.val_add]
  let M := (N * 2 : ℕ+).val
  have hm : M = N.val * 2 := rfl
  have h := Nat.mod_add_div ((x i).val + (d i).val) N.val
  have hc := congrArg (fun n : ℕ => (n : ZMod M)) h
  simp only [Nat.cast_add, Nat.cast_mul] at hc ⊢
  have hM : (2 : ZMod M) * (N.val : ZMod M) = 0 := by
    rw [mul_comm, ← Nat.cast_ofNat, ← Nat.cast_mul, ← hm]
    simp
  calc
    _ = 2 * ((x i).val + (d i).val : ZMod M) + 1 := by
      linear_combination (2 : ZMod M) * hc - ((x i).val + (d i).val) / N.val * hM
    _ = _ := by ring

theorem fermionLinks_translate (d : Paper.Lattice N) (U : GaugeField (N * 2)) :
    fermionLinks (translateGauge (fineDisplacement d) U) = translateGauge d (fermionLinks U) := by
  funext ⟨x, i⟩
  change U (fineSite x + fineDisplacement d, i) *
      U (fineSite x + unitStep i + fineDisplacement d, i) =
    U (fineSite (x + d), i) * U (fineSite (x + d) + unitStep i, i)
  rw [fineSite_translate, add_right_comm (fineSite x) (unitStep i) (fineDisplacement d)]

/-- Antiperiodic seam sign on directed edge `(x, i)`. -/
def seam (cut x : Paper.Lattice N) (i : Fin 4) : ℂ := if x i = cut i then -1 else 1

@[simp] theorem seam_sq (cut x : Paper.Lattice N) (i : Fin 4) :
    seam cut x i * seam cut x i = 1 := by
  unfold seam; split <;> simp

@[simp] theorem seam_star (cut x : Paper.Lattice N) (i : Fin 4) :
    star (seam cut x i) = seam cut x i := by
  unfold seam; split <;> simp

theorem seam_unit_covariant (cut x : Paper.Lattice N) (i μ : Fin 4) :
    seam cut (x + unitStep μ) i = seam cut x μ * seam cut (x + unitStep i) μ * seam cut x i := by
  by_cases h : i = μ
  · subst i
    rw [mul_comm (seam cut x μ), mul_assoc, seam_sq, mul_one]
  · have h1 : seam cut (x + unitStep μ) i = seam cut x i := by simp [seam, unitStep, h]
    have h2 : seam cut (x + unitStep i) μ = seam cut x μ := by simp [seam, unitStep, Ne.symm h]
    rw [h1, h2, seam_sq, one_mul]

/-- Component permutation induced by a coarse site translation. -/
def componentTranslation (d : Paper.Lattice N) : Component N ≃ Component N :=
  Equiv.prodCongr (siteTranslation d) (Equiv.refl _)

@[simp] theorem componentTranslation_fst (d : Paper.Lattice N) (p : Component N) :
    (componentTranslation d p).1 = p.1 + d := rfl

@[simp] theorem componentTranslation_snd (d : Paper.Lattice N) (p : Component N) :
    (componentTranslation d p).2 = p.2 := rfl

theorem componentTranslation_sign (d : Paper.Lattice N) :
    Equiv.Perm.sign (componentTranslation d) = 1 := by
  classical
  have he : componentTranslation d =
      Equiv.prodCongrLeft (fun _ : Fin 4 × Fin 3 => siteTranslation d) := by
    ext p <;> rfl
  rw [he, Equiv.Perm.sign_prodCongrLeft]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [show 4 * 3 = 2 * 6 by decide, pow_mul, Int.units_sq, one_pow]

theorem hopping_unit_covariant (cut : Paper.Lattice N) (U : GaugeField N)
    (i μ : Fin 4) (p q : Component N) :
    hopping cut U i (componentTranslation (unitStep μ) p) (componentTranslation (unitStep μ) q) =
      seam cut p.1 μ * seam cut q.1 μ * hopping cut (translateGauge (unitStep μ) U) i p q := by
  change (if p.1 + unitStep μ + unitStep i = q.1 + unitStep μ then
      seam cut (p.1 + unitStep μ) i * ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 *
        adjoint (U (p.1 + unitStep μ, i)) p.2.2 q.2.2) else 0) =
      seam cut p.1 μ * seam cut q.1 μ * (if p.1 + unitStep i = q.1 then
        seam cut p.1 i * ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 *
          adjoint (U (p.1 + unitStep μ, i)) p.2.2 q.2.2) else 0)
  have he : p.1 + unitStep μ + unitStep i = q.1 + unitStep μ ↔ p.1 + unitStep i = q.1 := by
    rw [add_right_comm p.1 (unitStep μ) (unitStep i), add_right_cancel_iff]
  by_cases h : p.1 + unitStep i = q.1
  · simp only [if_pos (he.mpr h), if_pos h]
    rw [seam_unit_covariant, h]
    ring
  · simp only [if_neg (mt he.mp h), if_neg h, mul_zero]

/-- Signed permutation matrix for a unit shift along axis `μ` preserving the AP seam `cut`. -/
def signedRows (cut : Paper.Lattice N) (μ : Fin 4) : FieldOp N :=
  (Matrix.diagonal (fun p : Component N => seam cut p.1 μ)).submatrix id
    (componentTranslation (unitStep μ)).symm

@[simp] theorem signedRows_apply (cut : Paper.Lattice N) (μ : Fin 4) (p q : Component N) :
    signedRows cut μ p q =
      if componentTranslation (unitStep μ) p = q then seam cut p.1 μ else 0 := by
  classical
  unfold signedRows
  rw [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
  simp [Equiv.eq_symm_apply]

theorem signedRows_det (cut : Paper.Lattice N) (μ : Fin 4) :
    (signedRows cut μ).det = 1 := by
  classical
  unfold signedRows
  rw [Matrix.det_permute']
  change (↑↑(Equiv.Perm.sign ((componentTranslation (unitStep μ))⁻¹)) : ℂ) * _ = 1
  rw [Equiv.Perm.sign_inv, componentTranslation_sign, Matrix.det_diagonal]
  simp only [Units.val_one, Int.cast_one, one_mul]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro x _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  unfold seam
  split <;> norm_num

private theorem signedRows_mul (cut : Paper.Lattice N) (μ : Fin 4)
    (A : FieldOp N) (p q : Component N) :
    (signedRows cut μ * A) p q =
      seam cut p.1 μ * A (componentTranslation (unitStep μ) p) q := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (componentTranslation (unitStep μ) p)]
  · rw [signedRows_apply, if_pos rfl]
  · intro j _ hn
    rw [signedRows_apply, if_neg (Ne.symm hn), zero_mul]
  · simp

private theorem mul_signedRows_star (cut : Paper.Lattice N) (μ : Fin 4)
    (A : FieldOp N) (p q : Component N) :
    (A * star (signedRows cut μ)) p q =
      A p (componentTranslation (unitStep μ) q) * seam cut q.1 μ := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (componentTranslation (unitStep μ) q)]
  · rw [Matrix.star_apply, signedRows_apply, if_pos rfl, seam_star]
  · intro j _ hn
    rw [Matrix.star_apply, signedRows_apply, if_neg (Ne.symm hn), star_zero, mul_zero]
  · simp

theorem signedRows_star_eq_transpose (cut : Paper.Lattice N) (μ : Fin 4) :
    star (signedRows cut μ) = (signedRows cut μ)ᵀ := by
  ext p q
  rw [Matrix.star_apply, Matrix.transpose_apply, signedRows_apply]
  split_ifs <;> simp

theorem signedRows_unitary (cut : Paper.Lattice N) (μ : Fin 4) :
    signedRows cut μ ∈ unitaryGroup (Component N) ℂ := by
  classical
  rw [mem_unitaryGroup_iff]
  ext p q
  rw [mul_signedRows_star, signedRows_apply]
  by_cases h : p = q
  · subst q
    rw [if_pos rfl, seam_sq, Matrix.one_apply_eq]
  · rw [if_neg ((componentTranslation (unitStep μ)).injective.ne h), zero_mul, Matrix.one_apply_ne h]

theorem signedRows_mul_transpose (cut : Paper.Lattice N) (μ : Fin 4) :
    signedRows cut μ * (signedRows cut μ)ᵀ = 1 := by
  rw [← signedRows_star_eq_transpose]
  exact mem_unitaryGroup_iff.mp (signedRows_unitary cut μ)

theorem signedRows_transpose_mul (cut : Paper.Lattice N) (μ : Fin 4) :
    (signedRows cut μ)ᵀ * signedRows cut μ = 1 := by
  rw [← signedRows_star_eq_transpose]
  exact mem_unitaryGroup_iff'.mp (signedRows_unitary cut μ)

private def signedUnitary (cut : Paper.Lattice N) (μ : Fin 4) : YM.CF.UNI (Component N) :=
  ⟨signedRows cut μ, signedRows_unitary cut μ⟩

private abbrev shiftConj (cut : Paper.Lattice N) (μ : Fin 4) := YM.CF.twist (signedUnitary cut μ)

private theorem shiftConj_entry (cut : Paper.Lattice N) (μ : Fin 4)
    (A : FieldOp N) (p q : Component N) :
    shiftConj cut μ A p q = seam cut p.1 μ * seam cut q.1 μ *
      A (componentTranslation (unitStep μ) p) (componentTranslation (unitStep μ) q) := by
  rw [YM.CF.twist_formula]
  change (signedRows cut μ * A * star (signedRows cut μ)) p q = _
  rw [mul_signedRows_star, signedRows_mul]
  ring

private theorem shiftConj_hopping (cut : Paper.Lattice N) (μ i : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (hopping cut U i) = hopping cut (translateGauge (unitStep μ) U) i := by
  ext p q
  rw [shiftConj_entry, hopping_unit_covariant]
  calc
    _ = (seam cut p.1 μ * seam cut p.1 μ) * (seam cut q.1 μ * seam cut q.1 μ) *
        hopping cut (translateGauge (unitStep μ) U) i p q := by ring
    _ = _ := by rw [seam_sq, seam_sq, one_mul, one_mul]

private theorem shiftConj_spin (cut : Paper.Lattice N) (μ : Fin 4)
    (B : Matrix (Fin 4) (Fin 4) ℂ) :
    shiftConj cut μ (onSpin B) = onSpin B := by
  ext p q
  rw [shiftConj_entry]
  change seam cut p.1 μ * seam cut q.1 μ * (if p.1 + unitStep μ = q.1 + unitStep μ then
      B p.2.1 q.2.1 * (1 : Matrix (Fin 3) (Fin 3) ℂ) p.2.2 q.2.2 else 0) =
    (if p.1 = q.1 then B p.2.1 q.2.1 * (1 : Matrix (Fin 3) (Fin 3) ℂ) p.2.2 q.2.2 else 0)
  by_cases h : p.1 = q.1
  · simp only [h, if_true, seam_sq, one_mul]
  · have hn : p.1 + unitStep μ ≠ q.1 + unitStep μ := fun hh => h (add_right_cancel hh)
    simp [h, hn]

private theorem shiftConj_wilson (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (wilson cut U) = wilson cut (translateGauge (unitStep μ) U) := by
  simp only [wilson, map_add, map_sub, map_neg, map_one, map_sum, map_smul, map_star, map_mul,
    shiftConj_hopping, shiftConj_spin]

private theorem shiftConj_hermitianWilson (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (hermitianWilson cut U) = hermitianWilson cut (translateGauge (unitStep μ) U) := by
  simp only [hermitianWilson, map_mul, shiftConj_wilson, shiftConj_spin]

section OverlapShift
attribute [local instance] YM.CF.opCStarAlgebra

private theorem hermitianWilson_selfAdjoint (cut : Paper.Lattice N) (U : GaugeField N) :
    IsSelfAdjoint (hermitianWilson cut U) := by
  rw [← Paper.hermitian_is]
  exact (YM.CF.Lat.frame adjointHom U cut).selfadjoint

set_option maxHeartbeats 1800000 in
private theorem shiftConj_sign (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (cfc Real.sign (hermitianWilson cut U)) =
      cfc Real.sign (shiftConj cut μ (hermitianWilson cut U)) := by
  have ha := hermitianWilson_selfAdjoint cut U
  have hcont : Continuous (shiftConj cut μ) := by
    have h : ⇑(shiftConj cut μ) =
        fun A : FieldOp N => signedRows cut μ * A * star (signedRows cut μ) := by
      funext A; exact YM.CF.twist_formula _ _
    rw [h]
    fun_prop
  exact StarAlgHomClass.map_cfc (R := ℝ) (S := ℝ) (A := FieldOp N) (B := FieldOp N)
    (p := IsSelfAdjoint) (q := IsSelfAdjoint) (shiftConj cut μ) Real.sign (hermitianWilson cut U)
    ((hermitianWilson cut U).finite_real_spectrum.continuousOn _) hcont ha (ha.map (shiftConj cut μ))

/-- Literal `Paper.overlap` is unitarily covariant under the signed unit translation. -/
theorem shiftConj_overlap (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (overlap cut U) = overlap cut (translateGauge (unitStep μ) U) := by
  simp only [overlap, map_smul, map_add, map_mul, map_one, shiftConj_spin, shiftConj_sign,
    shiftConj_hermitianWilson]

end OverlapShift

theorem signedRows_majorana_congr (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    (signedRows cut μ)ᵀ * (onSpin chargeConj * overlap cut (translateGauge (unitStep μ) U)) *
      signedRows cut μ = onSpin chargeConj * overlap cut U := by
  have h : signedRows cut μ * (onSpin chargeConj * overlap cut U) * (signedRows cut μ)ᵀ =
      onSpin chargeConj * overlap cut (translateGauge (unitStep μ) U) := by
    rw [← signedRows_star_eq_transpose]
    change shiftConj cut μ (onSpin chargeConj * overlap cut U) = _
    rw [map_mul, shiftConj_spin, shiftConj_overlap]
  calc
    _ = (signedRows cut μ)ᵀ *
        (signedRows cut μ * (onSpin chargeConj * overlap cut U) * (signedRows cut μ)ᵀ) *
        signedRows cut μ := by rw [h]
    _ = ((signedRows cut μ)ᵀ * signedRows cut μ) * (onSpin chargeConj * overlap cut U) *
        ((signedRows cut μ)ᵀ * signedRows cut μ) := by noncomm_ring
    _ = onSpin chargeConj * overlap cut U := by
      rw [signedRows_transpose_mul, one_mul, mul_one]

/-- Unit translation along axis `μ` on literal `Paper.Target` Grassmann observables. -/
def unitTranslateObs (μ : Fin 4) (O : Observable N) : Observable N := fun U =>
  subst (signedRows (opposite N) μ) (O (translateGauge (fineDisplacement (unitStep μ)) U))

/-- Exact inverse unit translation along axis `μ`. -/
def unitTranslateObsInv (μ : Fin 4) (O : Observable N) : Observable N := fun U =>
  subst (signedRows (opposite N) μ)ᵀ (O (translateGauge (-fineDisplacement (unitStep μ)) U))

theorem unitTranslateObs_right_inv (μ : Fin 4) (O : Observable N) :
    unitTranslateObs μ (unitTranslateObsInv μ O) = O := by
  funext U
  unfold unitTranslateObs unitTranslateObsInv
  rw [translateGauge_comp, neg_add_cancel, translateGauge_zero, subst_comp,
    signedRows_transpose_mul, subst_one]

theorem unitTranslateObs_left_inv (μ : Fin 4) (O : Observable N) :
    unitTranslateObsInv μ (unitTranslateObs μ O) = O := by
  funext U
  unfold unitTranslateObs unitTranslateObsInv
  dsimp only
  rw [translateGauge_comp, add_neg_cancel, translateGauge_zero, subst_comp,
    signedRows_mul_transpose, subst_one]

private theorem signed_berezin_shift (cut : Paper.Lattice N) (μ : Fin 4)
    (U : GaugeField N) (A : Grassmann N) :
    berezinOn (gaussianOn (onSpin chargeConj * overlap cut U) * subst (signedRows cut μ) A) =
      berezinOn (gaussianOn (onSpin chargeConj * overlap cut (translateGauge (unitStep μ) U)) * A) := by
  have hgauss : subst (signedRows cut μ)
      (gaussianOn (onSpin chargeConj * overlap cut (translateGauge (unitStep μ) U))) =
      gaussianOn (onSpin chargeConj * overlap cut U) := by
    rw [gaussian_subst, signedRows_majorana_congr]
  rw [← hgauss, ← map_mul, berezin_subst, signedRows_det, one_mul]

/-- Exact invariance of `Paper.latticeIntegral` under a signed unit translation along axis `μ`. -/
theorem actual_latticeIntegral_unit_translate (β : ℝ) (c : SU2 → ℝ) (μ : Fin 4)
    (O : Observable N) :
    latticeIntegral β c (unitTranslateObs μ O) = latticeIntegral β c O := by
  let d := fineDisplacement (unitStep μ : Paper.Lattice N)
  let G : GaugeField (N * 2) → ℂ := fun U => (wilsonWeight β c U : ℂ) *
    berezinOn (gaussianOn (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)
  change (∫ U, (wilsonWeight β c U : ℂ) *
      berezinOn (gaussianOn (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) *
        unitTranslateObs μ O U) ∂gaugeMeasure (N * 2)) =
    ∫ U, G U ∂gaugeMeasure (N * 2)
  rw [← integral_translateGauge d G]
  apply integral_congr_ae
  apply ae_of_all
  intro U
  dsimp only [G, unitTranslateObs, d]
  rw [wilsonWeight_translate, fermionLinks_translate, signed_berezin_shift]

/-- Exact invariance of `Paper.latticeIntegral` under inverse unit translation along axis `μ`. -/
theorem actual_latticeIntegral_unit_translate_inv (β : ℝ) (c : SU2 → ℝ) (μ : Fin 4)
    (O : Observable N) :
    latticeIntegral β c (unitTranslateObsInv μ O) = latticeIntegral β c O := by
  calc
    latticeIntegral β c (unitTranslateObsInv μ O)
      = latticeIntegral β c (unitTranslateObs μ (unitTranslateObsInv μ O)) :=
        (actual_latticeIntegral_unit_translate β c μ _).symm
    _ = latticeIntegral β c O := by rw [unitTranslateObs_right_inv]

/-- Signed shift along one coordinate axis `μ` by any integer `s : ℤ`. -/
def axisShiftObs (μ : Fin 4) : ℤ → Observable N → Observable N
  | Int.ofNat k => (unitTranslateObs μ)^[k]
  | Int.negSucc k => (unitTranslateObsInv μ)^[k + 1]

theorem actual_latticeIntegral_axisShift (β : ℝ) (c : SU2 → ℝ) (μ : Fin 4)
    (s : ℤ) (O : Observable N) :
    latticeIntegral β c (axisShiftObs μ s O) = latticeIntegral β c O := by
  cases s with
  | ofNat k =>
    induction k generalizing O with
    | zero => rfl
    | succ k ih =>
      simp only [axisShiftObs, Function.iterate_succ_apply]
      exact (ih _).trans (actual_latticeIntegral_unit_translate β c μ O)
  | negSucc k =>
    change latticeIntegral β c ((unitTranslateObsInv μ)^[k + 1] O) = _
    induction (k + 1) generalizing O with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply]
      exact (ih _).trans (actual_latticeIntegral_unit_translate_inv β c μ O)

/-- Full `ℤ⁴` (`Index`) torus shift action on literal `Paper.Target` observables. -/
def shiftObs (q : Index) (O : Observable N) : Observable N :=
  axisShiftObs 0 (q 0) (axisShiftObs 1 (q 1) (axisShiftObs 2 (q 2) (axisShiftObs 3 (q 3) O)))

/-- Unconditional `ℤ⁴` shift invariance of `Paper.latticeIntegral`. -/
theorem actual_latticeIntegral_shift (β : ℝ) (c : SU2 → ℝ) (q : Index) (O : Observable N) :
    latticeIntegral β c (shiftObs q O) = latticeIntegral β c O := by
  unfold shiftObs
  rw [actual_latticeIntegral_axisShift, actual_latticeIntegral_axisShift,
    actual_latticeIntegral_axisShift, actual_latticeIntegral_axisShift]

/-- Unconditional `ℤ⁴` shift invariance of `Paper.expectation` (for all `N, β, c, q, O`). -/
theorem actual_expectation_shift (β : ℝ) (c : SU2 → ℝ) (q : Index) (O : Observable N) :
    expectation β c (shiftObs q O) = expectation β c O := by
  unfold expectation
  rw [actual_latticeIntegral_shift]

/-- Unconditional unit-step shift invariance of `Paper.expectation`. -/
theorem actual_expectation_unit_translate (β : ℝ) (c : SU2 → ℝ) (μ : Fin 4) (O : Observable N) :
    expectation β c (unitTranslateObs μ O) = expectation β c O := by
  unfold expectation
  rw [actual_latticeIntegral_unit_translate]

end TargetActualBoard
