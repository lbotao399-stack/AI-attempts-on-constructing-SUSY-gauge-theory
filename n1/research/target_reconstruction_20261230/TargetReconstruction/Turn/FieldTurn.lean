import TargetReconstruction.Turn.Nodes
import Step08ActualFineFaceReadReflection
import Step08ActualAxisPermutationGeometry
import Step08ActualBilinearReflectionSplit

/-! # The quarter turn of the local fields -/

namespace TargetReconstruction
open Matrix Complex Paper
noncomputable section

variable {N : ℕ+} {i j : Fin 4}

private lemma spin_form (ne : i ≠ j) (u : Bool) :
    (quarterSpin i j)ᵀ * chiralBilinearSpinMatrix u * quarterSpin i j = chiralBilinearSpinMatrix u := by
  let G := gamma i * gamma j
  have hi : gamma i * gamma i = 1 := YM.CF.gammaOne i
  have hj : gamma j * gamma j = 1 := YM.CF.gammaOne j
  have hji : gamma j * gamma i = -(gamma i * gamma j) := YM.CF.gammaSwap j i ne.symm
  have hsq : G * G = -1 := by
    unfold G
    rw [mul_assoc, ← mul_assoc (gamma j), hji, neg_mul, mul_assoc, hj, mul_one, mul_neg, hi]
  have hc : Gᵀ * chargeConj = -(chargeConj * G) := by
    unfold G
    rw [transpose_mul, mul_assoc, gamma_charge, mul_neg, ← mul_assoc, gamma_charge, neg_mul,
      neg_neg, mul_assoc, hji, mul_neg]
  have hf (k : Fin 4) : gammaFive * gamma k = -(gamma k * gammaFive) := YM.CF.gradingSwap k
  have hg : gammaFive * G = G * gammaFive := by
    unfold G
    rw [← mul_assoc, hf, neg_mul, mul_assoc, hf, mul_neg, neg_neg, mul_assoc]
  have hm : Gᵀ * chiralBilinearSpinMatrix u = -(chiralBilinearSpinMatrix u * G) := by
    unfold chiralBilinearSpinMatrix
    rw [← mul_assoc, hc, neg_mul, mul_assoc chargeConj, mul_assoc chargeConj _ G]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, one_mul, mul_one, hg]
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  change (((√2 : ℝ) : ℂ)⁻¹ • (1 + G))ᵀ * chiralBilinearSpinMatrix u * (((√2 : ℝ) : ℂ)⁻¹ • (1 + G)) = _
  rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
    transpose_add, transpose_one, add_mul, one_mul, hm, mul_add, mul_one, add_mul,
    neg_mul, mul_assoc, hsq, mul_neg, mul_one, neg_neg]
  module

open Classical in
private lemma turn_generator (i j : Fin 4) (x : Lattice N) (α : Fin 4) (a : Fin 3) :
    quarterGluino i j (gluino (x,α,a)) =
      (if AtQuarterSeam j x then -1 else 1 : ℂ) • ∑ β, quarterSpin i j α β • gluino (quarterSite i j x,β,a) := by
  unfold quarterGluino gluino
  rw [ExteriorAlgebra.map_apply_ι, LinearMap.sum_apply, Finset.sum_eq_single (x,α,a)]
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_same,
      one_smul, map_sum, map_smul, Finset.smul_sum, mul_smul]
  · intro p _ hp
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hp,
      zero_smul, Finset.sum_const_zero]
  · simp

private lemma turn_bilinear (ne : i ≠ j) (x : Lattice N) (u : Bool) :
    quarterGluino i j (plainBilinear x u) = plainBilinear (quarterSite i j x) u := by
  classical
  rw [plainBilinear_site_form, plainBilinear_site_form, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  congr 1
  have h : subst (quarterSpin i j) (Paper.form (chiralBilinearSpinMatrix u)) = Paper.form (chiralBilinearSpinMatrix u) := by
    rw [subst_form, spin_form ne]
  conv_rhs => rw [← h]
  have hs : (if AtQuarterSeam j x then -1 else 1 : ℂ) * (if AtQuarterSeam j x then -1 else 1 : ℂ) = 1 := by
    split <;> simp
  simp only [Paper.form, map_smul, map_sum, map_mul, siteSpinInsert_gen, turn_generator, subst_gen (quarterSpin i j),
    smul_mul_smul_comm, hs, one_smul]

private lemma fine_turn (i j : Fin 4) (x : Lattice N) :
    quarterFine i j (fineSite x) = fineSite (quarterSite i j x) := by
  funext k
  simp only [quarterFine, fineSite_double, quarterSite]
  split_ifs <;> simp only [map_neg]
  ring

private lemma step_back (ne : i ≠ j) (z : Paper.Lattice (N*2)) :
    quarterFine i j (z + unitStep j) = quarterFine i j z - unitStep i := by
  funext k
  by_cases h : k = j
  · subst k
    simp [quarterFine, unitStep, ne, ne.symm]
    exact (add_zero _).trans (sub_zero _).symm
  by_cases g : k = i
  · subst k
    simp [quarterFine, unitStep, ne]
    exact sub_add_eq_sub_sub _ _ _
  simp [quarterFine, unitStep, h, g]
  exact (add_zero _).trans (sub_zero _).symm

private lemma step_forward (ne : i ≠ j) (z : Paper.Lattice (N*2)) {k : Fin 4} (hk : k ≠ j) :
    quarterFine i j (z + unitStep k) = quarterFine i j z + unitStep (Equiv.swap i j k) := by
  funext l
  by_cases h : k = i
  · subst k
    by_cases g : l = j
    · subst l
      simp [quarterFine, unitStep]
    by_cases f : l = i
    · subst l
      simp [quarterFine, unitStep, ne, ne.symm]
      exact (congrArg (fun t => 2 - t) (add_zero (z j))).trans (add_zero _).symm
    simp [quarterFine, unitStep, g, f]
  rw [Equiv.swap_apply_of_ne_of_ne h hk]
  by_cases g : l = j
  · subst l
    simp [quarterFine, unitStep, Ne.symm h, hk.symm]
  by_cases f : l = i
  · subst l
    simp [quarterFine, unitStep, ne, Ne.symm h, hk.symm]
    exact (congrArg (fun t => 2 - t) (add_zero (z j))).trans (add_zero _).symm
  simp [quarterFine, g, f]

private lemma forward_link (U : GaugeField (N*2)) (z : Paper.Lattice (N*2)) {k : Fin 4} (hk : k ≠ j) :
    quarterLinks i j U (z,k) = U (quarterFine i j z, Equiv.swap i j k) := by
  by_cases h : k = i
  · subst k
    simp [quarterLinks, hk]
  simp [quarterLinks, h, hk, Equiv.swap_apply_of_ne_of_ne h hk]

private lemma back_link (ne : i ≠ j) (U : GaugeField (N*2)) (z : Paper.Lattice (N*2)) :
    quarterLinks i j U (z,j) = (U (quarterFine i j z - unitStep i, i))⁻¹ := by
  simp [quarterLinks, step_back ne]

private lemma back_face (ne : i ≠ j) (U : GaugeField (N*2)) (z : Paper.Lattice (N*2)) {k : Fin 4} (hk : k ≠ j) :
    let w := quarterFine i j z - unitStep i
    plaquette (quarterLinks i j U) z k j =
      ((U (w,i))⁻¹ * plaquette U w (Equiv.swap i j k) i * U (w,i))⁻¹ := by
  dsimp only
  simp only [plaquette, forward_link (i := i) U _ hk, back_link ne, step_forward ne _ hk,
    step_back ne, sub_add_cancel, add_sub_right_comm (quarterFine i j z) (unitStep (Equiv.swap i j k))]
  group

private lemma corner_face (ne : i ≠ j) (U : GaugeField (N*2)) (z : Paper.Lattice (N*2))
    {ρ σ : Fin 4} (h : ρ ≠ σ) (h' : ρ = j ∨ σ = j) :
    let w := quarterFine i j z - unitStep i
    plaquette (quarterLinks i j U) z ρ σ =
      ((U (w,i))⁻¹ * plaquette U w (Equiv.swap i j ρ) (Equiv.swap i j σ) * U (w,i))⁻¹ := by
  dsimp only
  rcases h' with rfl | rfl
  · rw [actual_plaquette_swap_axes, back_face ne U z h.symm, Equiv.swap_apply_right,
      actual_plaquette_swap_axes U _ (Equiv.swap i ρ σ) i]
    group
  · rw [Equiv.swap_apply_right]
    exact back_face ne U z h

private def axisFactor (j k : Fin 4) : ℂ := if k = j then -1 else 1

private lemma strength_coeff (ne : i ≠ j) (x : Lattice N) (U : GaugeField (N*2)) (ρ σ : Fin 4) (a : Fin 3) :
    fieldStrength (quarterLinks i j U) x ρ σ a =
      axisFactor j ρ * axisFactor j σ * fieldStrength U (quarterSite i j x) (Equiv.swap i j ρ) (Equiv.swap i j σ) a -
      (if ρ ≠ σ ∧ (ρ = j ∨ σ = j) then cornerStrength i U (quarterSite i j x) (Equiv.swap i j ρ) (Equiv.swap i j σ) a else 0) := by
  by_cases h : ρ = σ
  · subst σ
    by_cases g : ρ = j <;> simp [axisFactor, g, fieldStrength, plaquette]
  by_cases h' : ρ = j ∨ σ = j
  · have hs : axisFactor j ρ * axisFactor j σ = -1 := by
      rcases h' with e | e
      · subst ρ
        simp [axisFactor, Ne.symm h]
      · subst σ
        simp [axisFactor, h]
    rw [if_pos ⟨h,h'⟩, hs]
    simp only [cornerStrength, fieldStrength, corner_face ne U (fineSite x) h h', fine_turn, su2_pauli_trace_inv_actual]
    ring
  · obtain ⟨hr, hs⟩ := not_or.mp h'
    simp only [axisFactor, if_neg hr, if_neg hs, one_mul, if_neg (mt And.right h'), sub_zero, fieldStrength,
      plaquette, forward_link (i := i) U _ hr, forward_link (i := i) U _ hs, step_forward ne _ hr, step_forward ne _ hs, fine_turn]

private lemma strength_labels (i j ρ σ α : Fin 4) (y : Lattice N) (U : GaugeField (N*2)) :
    ∑ m, quarterLabel i j (.strength ρ σ α) m • latticeField y U m =
      ∑ a, ∑ β, (axisFactor j ρ * axisFactor j σ * fieldStrength U y (Equiv.swap i j ρ) (Equiv.swap i j σ) a *
        quarterSpin i j α β) • gluino (y,β,a) := by
  let e : Bool ⊕ (Fin 4 × Fin 4 × Fin 4) ≃ Field :=
    ⟨fun | .inl u => .bilinear u | .inr p => .strength p.1 p.2.1 p.2.2,
     fun | .bilinear u => .inl u | .strength r s b => .inr (r,s,b),
     fun x => by cases x <;> rfl, fun x => by cases x <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, quarterLabel, zero_smul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single (Equiv.swap i j ρ)]
  · rw [Finset.sum_eq_single (Equiv.swap i j σ)]
    · simp only [quarterSign, if_true, latticeField, Finset.smul_sum, smul_smul, axisFactor]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun β _ => ?_
      rw [mul_right_comm]
    · intro k _ hk
      simp [quarterSign, hk]
    · simp
  · intro k _ hk
    simp [quarterSign, hk]
  · simp

open Classical in
private lemma turn_strength (ne : i ≠ j) (x : Lattice N) (U : GaugeField (N*2)) (ρ σ α : Fin 4) :
    quarterGluino i j (latticeField x (quarterLinks i j U) (.strength ρ σ α)) =
      (if AtQuarterSeam j x then -1 else 1 : ℂ) •
        (∑ m, quarterLabel i j (.strength ρ σ α) m • latticeField (quarterSite i j x) U m +
          cornerDefect i j (quarterSite i j x) U (.strength ρ σ α)) := by
  rw [strength_labels, latticeField, map_sum]
  simp only [map_smul, turn_generator]
  have pull (a : Fin 3) :
      fieldStrength (quarterLinks i j U) x ρ σ a •
        ((if AtQuarterSeam j x then -1 else 1 : ℂ) • ∑ β, quarterSpin i j α β • gluino (quarterSite i j x,β,a)) =
      (if AtQuarterSeam j x then -1 else 1 : ℂ) •
        (fieldStrength (quarterLinks i j U) x ρ σ a • ∑ β, quarterSpin i j α β • gluino (quarterSite i j x,β,a)) :=
    smul_comm _ _ _
  simp only [pull, ← Finset.smul_sum]
  congr 1
  simp only [Finset.smul_sum, smul_smul, strength_coeff ne, cornerDefect]
  by_cases h : ρ ≠ σ ∧ (ρ = j ∨ σ = j)
  · simp only [if_pos h, sub_mul, sub_smul, Finset.sum_sub_distrib, ← sub_eq_add_neg]
  · simp only [if_neg h, sub_zero, add_zero]

theorem fieldTurn : FieldTurn := by
  classical
  intro N i j ne x U l
  cases l with
  | bilinear u =>
    rw [Finset.sum_eq_single (.bilinear u)]
    · simp only [Field.fermionic, and_false, if_false, quarterLabel, if_true, cornerDefect, add_zero, one_smul]
      change quarterGluino i j (plainBilinear x u - 6 • (1 : Grassmann N)) =
        plainBilinear (quarterSite i j x) u - 6 • (1 : Grassmann N)
      rw [map_sub, turn_bilinear ne, map_nsmul, map_one]
    · intro m _ hm
      cases m with
      | bilinear v =>
        have h : u ≠ v := fun e => hm (by rw [e])
        simp [quarterLabel, h]
      | strength => simp [quarterLabel]
    · simp
  | strength ρ σ α =>
    simpa only [Field.fermionic, and_true] using turn_strength ne x U ρ σ α

end
end TargetReconstruction
