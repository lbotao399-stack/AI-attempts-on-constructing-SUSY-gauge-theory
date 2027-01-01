import TargetReconstruction.TargetCutoffs.Nodes
import FiniteTargetCorrelation

/-! # One lattice step and the local fields of the target -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Paper Step17Prep.Finite
noncomputable section

variable {N : ℕ+}

private lemma fine_unitStep (μ : Fin 4) :
    fineDisplacement (unitStep μ : Lattice N) = unitStep μ + unitStep μ := by
  funext i
  by_cases h : i = μ
  · subst i
    simp only [fineDisplacement, unitStep, Pi.add_apply, Pi.single_eq_same, ZMod.val_one_eq_one_mod]
    have e : 2 * (1 % N.val) = 2 % (N * 2 : ℕ+).val := by
      change _ = 2 % (N.val * 2)
      rw [Nat.mul_comm N.val]
      simpa only [Nat.mul_one] using (Nat.mul_mod_mul_left 2 1 N.val).symm
    rw [e, ZMod.natCast_mod]
    norm_num
  · simp only [fineDisplacement, unitStep, Pi.add_apply, Pi.single_eq_of_ne h, ZMod.val_zero, mul_zero, Nat.cast_zero, add_zero]

private lemma stepLinks_eq (μ : Fin 4) (U : GaugeField (N*2)) :
    stepLinks μ U = translateGauge (fineDisplacement (unitStep μ : Lattice N)) U := by
  rw [fine_unitStep]
  funext e
  simp only [stepLinks, translateGauge, add_assoc]

/-- Translating a tame observable preserves measurability and its bounds. -/
theorem stepTame : StepTame := by
  intro N μ O hO r
  have hm : Measurable (stepLinks (N := N) μ) :=
    measurable_pi_lambda _ fun e => measurable_pi_apply (e.1 + unitStep μ + unitStep μ, e.2)
  obtain ⟨h, C, hC⟩ := hO (r.comp (stepGluino μ).toLinearMap)
  exact ⟨h.comp hm, C, fun U => hC (stepLinks μ U)⟩

private lemma stepGluino_generator (μ : Fin 4) (p : Component N) :
    stepGluino μ (gluino p) = seam (targetCut N) p.1 μ • gluino (componentTranslation (unitStep μ) p) := by
  classical
  unfold stepGluino gluino
  rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
  congr 1
  funext q
  change (if AtSeam μ (q.1 - unitStep μ) then (-1 : ℂ) else 1) * (Pi.single p 1 : Component N → ℂ) (q.1 - unitStep μ, q.2) =
    seam (targetCut N) p.1 μ * (Pi.single (p.1 + unitStep μ, p.2) 1 : Component N → ℂ) q
  by_cases h : q = (p.1 + unitStep μ, p.2)
  · subst q
    simp [AtSeam, seam, targetCut]
  · have hn : (q.1 - unitStep μ, q.2) ≠ p := by
      intro e
      exact h (by rw [← e, sub_add_cancel])
    rw [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne h, mul_zero, mul_zero]

private lemma stepGluino_eq (μ : Fin 4) :
    stepGluino (N := N) μ = signedSubst (targetCut N) μ := by
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Component N)).ext
  intro p
  rw [Pi.basisFun_apply]
  change stepGluino μ (gluino p) = signedSubst (targetCut N) μ (gluino p)
  rw [stepGluino_generator, signedSubst_gluino]

/-- The signed lattice step preserves the normalized expectation. -/
theorem stepExpectation : StepExpectation := by
  intro N β c μ O
  have h : stepObservable μ O = translatedObservable μ O := by
    funext U
    rw [stepObservable, stepGluino_eq, stepLinks_eq]
    rfl
  rw [h, expectation_translate]

private lemma latticeField_tame (x : Lattice N) (l : Field) :
    Tame fun U => latticeField x U l := by
  cases l with
  | bilinear u =>
    simp only [latticeField]
    exact tame_const _
  | strength ρ σ α =>
    simp only [latticeField]
    refine Tame.sum _ fun a => ?_
    have hp : Continuous fun U : GaugeField (N*2) => plaquette U (fineSite x) ρ σ := by
      unfold plaquette
      fun_prop
    have hc : Continuous fun U => fieldStrength U x ρ σ a :=
      (Continuous.matrix_trace (continuous_const.mul (continuous_subtype_val.comp hp))).div_const _
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact Tame.smul hc.measurable ⟨C, fun U => hC U (Set.mem_univ _)⟩ (tame_const _)

private def parityFactor : Field → ℂ
  | .bilinear _ => 1
  | .strength _ _ _ => -1

private lemma covariance_parity (l m : Field) :
    covariance (-1) l m = parityFactor l * covariance 1 l m := by
  have hl : lorentz (-1) = lorentz 1 := by ext i j; simp [lorentz]
  have hs : spinor (-1)⁻¹ = -spinor 1⁻¹ := by
    have hi : (-1 : SL2)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
    simp only [spinor, hi, inv_one, SpecialLinearGroup.coe_neg, conjTranspose_neg]
    change _ = reindex finSumFinEquiv finSumFinEquiv (-fromBlocks (1 : SL2).val 0 0 (1 : SL2).valᴴ)
    rw [fromBlocks_neg, neg_zero]
  cases l <;> cases m <;> simp only [covariance, parityFactor, hl, hs] <;> simp

variable {o : Ops (Field → ℂ)} {Z : Matrix Field Field ℂ}

private lemma par_single_target (ho : ForTarget o) (l : Field) :
    o.par (Pi.single l 1) = parityFactor l • Pi.single l 1 := by
  have hn : IsConj (-1) (-1) := by
    unfold IsConj
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hi : IsConj 1 1 := by
    unfold IsConj
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e : (Pi.single l 1 : Field → ℂ) = fun m => covariance 1 l m := by
    simpa only [show ((1,1) : SL2 × SL2) = 1 from rfl, map_one, Module.End.one_apply] using ho.rot 1 1 hi l
  rw [Ops.par, ho.rot _ _ hn, e]
  funext m
  exact covariance_parity l m

private lemma par_target_apply (ho : ForTarget o) (v : Field → ℂ) (l : Field) :
    o.par v l = v l * parityFactor l := by
  conv_lhs => rw [show v = ∑ m, v m • (Pi.single m 1 : Field → ℂ) by rw [← pi_eq_sum_univ']]
  simp [map_sum, par_single_target ho, Finset.sum_apply, Pi.single_apply]

private lemma parity_gluino (p : Component N) : gluinoParity (gluino p) = -gluino p := by
  simp [gluinoParity, gluino, ExteriorAlgebra.map_apply_ι]

private lemma parity_latticeField (x : Lattice N) (U : GaugeField (N*2)) (l : Field) :
    gluinoParity (latticeField x U l) = parityFactor l • latticeField x U l := by
  cases l <;> simp only [latticeField, parityFactor, map_sum, map_sub, map_smul, map_mul, map_nsmul, map_one,
    parity_gluino, neg_mul_neg, one_smul, neg_one_smul, smul_neg, Finset.sum_neg_distrib]

private lemma parity_renField (hZ : PreservesParity Z) (x : Lattice N) (U : GaugeField (N*2)) (l : Field) :
    gluinoParity (renField Z l x U) = parityFactor l • renField Z l x U := by
  unfold renField
  simp only [map_sum, map_smul, parity_latticeField, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : l.fermionic ↔ m.fermionic
  · have e : parityFactor l = parityFactor m := by
      cases l <;> cases m <;> simp [Field.fermionic, parityFactor] at *
    rw [e, smul_comm]
  · simp [hZ l m h]

private def targetFieldsMap (N : ℕ+) (Z : Matrix Field Field ℂ) :
    (Field → ℂ) →ₗ[ℂ] (Lattice N → GaugeField (N*2) → Grassmann N) where
  toFun v x U := ∑ l, v l • renField Z l x U
  map_add' v w := by
    funext x U
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext x U
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private lemma targetFields_tame (v : Field → ℂ) (x : Lattice N) :
    Tame (targetFieldsMap N Z v x) := by
  change Tame fun U => ∑ l, v l • ∑ m, Z l m • latticeField x U m
  refine Tame.sum _ fun l => ?_
  have h : Tame fun U => ∑ m, Z l m • latticeField x U m :=
    Tame.sum _ fun m => (latticeField_tame x m).map (Z l m • LinearMap.id)
  exact Tame.smul (c := fun _ => v l) measurable_const ⟨‖v l‖, fun _ => le_rfl⟩ h

private lemma targetFields_parity (ho : ForTarget o) (hZ : PreservesParity Z) (v : Field → ℂ) (x : Lattice N) (U : GaugeField (N*2)) :
    targetFieldsMap N Z (o.par v) x U = gluinoParity (targetFieldsMap N Z v x U) := by
  change (∑ l, o.par v l • renField Z l x U) = gluinoParity (∑ l, v l • renField Z l x U)
  simp only [par_target_apply ho, mul_smul, map_sum, map_smul, parity_renField hZ]

open Classical in
private lemma target_step_coefficient (ho : ForTarget o) (μ : Fin 4) (v : Field → ℂ) (x : Lattice N) (l : Field) :
    (if AtSeam μ x then o.par v else v) l = v l * fieldSign (targetCut N) μ x l := by
  unfold AtSeam
  split_ifs with h <;> cases l <;> simp [par_target_apply ho, parityFactor, fieldSign, seam, targetCut, h]

open Classical in
private lemma targetFields_step (ho : ForTarget o) (hZ : PreservesParity Z) (μ : Fin 4) (v : Field → ℂ) (x : Lattice N) (U : GaugeField (N*2)) :
    stepGluino μ (targetFieldsMap N Z v x (stepLinks μ U)) =
      targetFieldsMap N Z (if AtSeam μ x then o.par v else v) (x + unitStep μ) U := by
  change stepGluino μ (∑ l, v l • renField Z l x (stepLinks μ U)) =
    ∑ l, (if AtSeam μ x then o.par v else v) l • renField Z l (x + unitStep μ) U
  rw [stepGluino_eq, stepLinks_eq, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, signedSubst_renField _ _ _ _ Z hZ, target_step_coefficient ho, mul_smul]

/-- A parity-preserving matrix gives local target fields with the prescribed seam sign. -/
theorem targetSiteFields : TargetSiteFields := by
  intro o ho N Z hZ
  refine ⟨⟨targetFieldsMap N Z, targetFields_tame, targetFields_parity ho hZ, targetFields_step ho hZ⟩, ?_⟩
  intro l x U
  change (∑ m, (Pi.single l 1 : Field → ℂ) m • renField Z m x U) = renField Z l x U
  simp [Pi.single_apply]

end
end TargetReconstruction
