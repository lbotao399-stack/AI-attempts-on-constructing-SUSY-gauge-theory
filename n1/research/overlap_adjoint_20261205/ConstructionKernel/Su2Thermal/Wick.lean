import Su2Thermal.Time

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/WickData.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {n : Shape}

def contactForm (n : Shape) : LinearMap.BilinForm ℂ (Test (Slot n)) :=
  pairing.comp (Matrix.vecMulLinear (-charge⁻¹))

theorem contact_read (u v : Test (Slot n)) :
    contactForm n u v = (u ᵥ* (-charge⁻¹)) ⬝ᵥ v := rfl

theorem inverse_charge : (-charge⁻¹ : Op n) = charge := by
  rw [Matrix.inv_eq_left_inv charge_inverse,neg_neg]

theorem contact_transpose : (charge (n:=n))ᵀ = -charge := by
  ext i j
  simp only [charge,liftSpin,Matrix.transpose_apply,Matrix.neg_apply]
  by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2
  · rw [if_pos h,if_pos ⟨h.1.symm,h.2.symm⟩,skew_charge]
  · rw [if_neg h,if_neg (fun he => h ⟨he.1.symm,he.2.symm⟩),neg_zero]

theorem contact_flip (u v : Test (Slot n)) : contactForm n v u = -contactForm n u v := by
  rw [contact_read,contact_read,inverse_charge,dotProduct_comm,
    ← Matrix.mulVec_transpose,contact_transpose,Matrix.neg_mulVec,dotProduct_neg,
    Matrix.dotProduct_mulVec]

theorem contact_alternating (n : Shape) (z : ℂ) :
    (z • contactForm n).toQuadraticMap =
      (0 : QuadraticForm ℂ (Test (Slot n))) - 0 := by
  ext u
  have h : contactForm n u u = 0 := by
    have ha := contact_flip u u
    apply (mul_eq_zero.mp (show (2:ℂ) * contactForm n u u = 0 by
      rw [two_mul,← sub_neg_eq_add,← ha,sub_self])).resolve_left
    norm_num
  change z • contactForm n u u = _
  rw [h,smul_zero,sub_zero]
  rfl

def wick (n : Shape) (z : ℂ) : Bra (Slot n) ≃ₗ[ℂ] Bra (Slot n) :=
  CliffordAlgebra.changeFormEquiv (contact_alternating n z)

def chart (r : FixedRegulator) (z : ℂ) (P : SourcePolynomial r) : SourcePolynomial r :=
  fun U => wick r.geometry.n z (P U)

def composeChart (r : FixedRegulator) (P Q : SourcePolynomial r) : SourcePolynomial r :=
  chart r (-1) (chart r 1 P * chart r 1 Q)

def chartNorm (r : FixedRegulator) (μ : ℝ) (P : SourcePolynomial r) :=
  testNorm r μ (chart r 1 P)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DegreeData.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

def cutSource (r : FixedRegulator) (d : ℕ) (P : SourcePolynomial r) : SourcePolynomial r :=
  fun U => degreeCut r.slots d (P U)

def degreeAtMost (r : FixedRegulator) (d : ℕ) (P : SourcePolynomial r) :=
  sameSource r (cutSource r d P) P

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/WickRule.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
variable {n : Shape} {k : ℕ}
open CliffordAlgebra
variable (z : ℂ) (u v : Test (Slot n)) (p : Bra (Slot n))

theorem wick_one (n : Shape) (z : ℂ) : wick n z 1 = 1 :=
  changeForm_one (contact_alternating n z)

theorem wick_letter : wick n z (gen u) = gen u := changeForm_ι (contact_alternating n z) _

theorem wick_pair : wick n z (gen u * gen v) = gen u * gen v -
    (z * contactForm n u v) • (1 : Bra (Slot n)) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact changeForm_ι_mul_ι (contact_alternating n z) u v

theorem wick_cancel : wick n (-z) (wick n z p) = p := by
  have he : wick n (-z) = (wick n z).symm := by
    rw [wick,wick,changeFormEquiv_symm]
    congr 1
    exact neg_smul z (contactForm n)
  rw [he,LinearEquiv.symm_apply_apply]

theorem wick_left : wick n z (gen u * p) =
    gen u * wick n z p - z • contractLeft (contactForm n u) (wick n z p) := by
  have h := changeForm_ι_mul (contact_alternating n z) u p
  rw [show (z • contactForm n) u = z • contactForm n u from rfl,map_smul,
    LinearMap.smul_apply] at h
  exact h

theorem wick_delete : contractLeft (contactForm n u) (wick n z p) =
    wick n z (contractLeft (contactForm n u) p) :=
  (changeForm_contractLeft (contact_alternating n z) _ _).symm

theorem wick_step : wick n z (gen u * p) =
    gen u * wick n z p - z • wick n z (contractLeft (contactForm n u) p) := by
  rw [wick_left,wick_delete]

theorem last_letter : p * gen u = gen u * involute p := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap a =>
    rw [AlgHom.commutes,Algebra.commutes]
  | add a b ha hb => rw [add_mul,map_add,mul_add,ha,hb]
  | ι_mul a t ha =>
    change gen t * a * gen u = gen u * involute (ι _ t * a)
    rw [mul_assoc,ha,map_mul,involute_ι,neg_mul,mul_neg,← mul_assoc,← mul_assoc]
    have h : gen t * gen u = -(gen u * gen t) :=
      eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [h,neg_mul]
    rfl

theorem delete_parity (d : Module.Dual ℂ (Test (Slot n))) :
    contractLeft d (involute p) = -involute (contractLeft d p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap a => rw [AlgHom.commutes,contractLeft_algebraMap,map_zero,neg_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,neg_add]
  | ι_mul a t ha =>
    rw [map_mul,involute_ι,neg_mul,map_neg,contractLeft_ι_mul,ha,contractLeft_ι_mul,
      map_sub,map_smul,map_mul,involute_ι,mul_neg,neg_mul]

theorem delete_right (d : Module.Dual ℂ (Test (Slot n))) :
    contractLeft d (involute p) = -contractRight p d := by
  induction p using CliffordAlgebra.right_induction with
  | algebraMap c => rw [AlgHom.commutes,contractLeft_algebraMap,contractRight_algebraMap,neg_zero]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,map_add,LinearMap.add_apply,neg_add]
  | mul_ι t a ha =>
    change contractLeft d (involute (a * gen t)) = -contractRight (a * ι _ t) d
    rw [last_letter,map_mul,show involute (gen t) = -ι _ t from involute_ι t,neg_mul,involute_involute,map_neg,
      contractLeft_ι_mul,contractRight_mul_ι]
    have h := delete_parity a d
    rw [ha,neg_inj] at h
    have e := last_letter t (involute (contractLeft d a))
    rw [involute_involute] at e
    rw [h]
    exact congrArg (fun w => -(d t • a - w)) e.symm

theorem wick_parity : wick n z (involute p) = involute (wick n z p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c => rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,wick_one,map_smul,map_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a t ha =>
    rw [map_mul,involute_ι,neg_mul,map_neg]
    change -wick n z (gen t * involute a) = involute (wick n z (gen t * a))
    rw [wick_left,wick_left,ha,delete_parity,map_sub,map_smul,map_mul]
    rw [gen,involute_ι,neg_mul,smul_neg,neg_sub]
    abel

theorem wick_right : wick n z (p * gen u) =
    wick n z p * gen u + z • contractRight (wick n z p) (contactForm n u) := by
  rw [last_letter,wick_left,wick_parity,delete_right,smul_neg,sub_neg_eq_add,last_letter]

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/WickContact.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable (u v : Test (Slot n))

theorem contact_site (i j : Slot n) :
    contactForm n (Pi.single i 1) (Pi.single j 1) =
      if i.1 = j.1 ∧ i.2.2 = j.2.2 then chargeSpin i.2.1 j.2.1 else 0 := by
  rw [contact_read,inverse_charge,Matrix.single_one_vecMul,dotProduct_single_one]
  rfl

theorem contact_field (U : Config n) (e : Even n.space) {β : ℝ} (h : gaugeDensity β U ≠ 0) :
    fieldWord U 1 2 ![u,v] = contactForm n u v := by
  let f : Fin 0 → Test (Slot n) := fun i => Fin.elim0 i
  have hh := field_contact β 1 U h f u (v ᵥ* (-charge))
  rw [unit_mass_matrix,Matrix.vecMul_vecMul,charge_inverse,Matrix.vecMul_one] at hh
  have eh : extendTest f u v = ![u,v] := by funext j; fin_cases j <;> rfl
  have ef : fieldWord U 1 0 f = 1 :=
    (field_read U 1 f).symm.trans (by rw [blade_nil,field_empty,unit_mass_vacuum e])
  rw [eh,ef,mul_one,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,
    Matrix.vecMul_neg,neg_dotProduct] at hh
  rw [hh,contact_flip v u,contact_read,inverse_charge]

theorem contact_length (e : Even n.space) :
    ‖contactForm n u v‖ ≤ len u * len v := by
  have ha : gaugeDensity 0 (1:Config n) ≠ 0 := (ActualU2GaugeMass.identity_gauge_positive 0).ne'
  have h := WardGram.absolute 0 1 1 ![u,v] e ha zero_le_one le_rfl
  rw [contact_field _ _ _ e ha,Fin.prod_univ_two] at h
  exact h

theorem contact_move (e : Even n.space) (τ : Move n) :
    contactForm n (τ.row u) (τ.row v) = contactForm n u v := by
  have ha : gaugeDensity 0 (1:Config n) ≠ 0 := (ActualU2GaugeMass.identity_gauge_positive 0).ne'
  have hb : gaugeDensity 0 (τ.cfg 1) ≠ 0 := by rw [τ.density_cfg]; exact ha
  have h := τ.source_factor 1 ha 1 ![u,v]
  have hw : (fun j : Fin 2 => τ.row (![u,v] j)) = ![τ.row u,τ.row v] := by
    funext j
    fin_cases j <;> rfl
  rw [hw,τ.det_one 1 e ha,mul_one,contact_field _ _ _ e ha,contact_field _ _ _ e hb] at h
  exact h

theorem contact_mirror (e : Even n.space) :
    contactForm n (mirrorRow n u) (mirrorRow n v) = -star (contactForm n u v) := by
  have ha : gaugeDensity 0 (1:Config n) ≠ 0 := (ActualU2GaugeMass.identity_gauge_positive 0).ne'
  have hb : gaugeDensity 0 (rcfg 3 (1:Config n)) ≠ 0 := by rw [density_rcfg]; exact ha
  have h := mirror_word 3 1 e ha 1 ![u,v]
  have hw : (fun j : Fin 2 => conjugateRow (-mirT 3) (![u,v] j.rev)) =
      ![mirrorRow n v,mirrorRow n u] := by
    funext j
    fin_cases j <;> rfl
  rw [hw,contact_field _ _ _ e hb,contact_field _ _ _ e ha,contact_flip] at h
  exact neg_eq_iff_eq_neg.mp h

theorem contact_reflected (e : Even n.space) :
    contactForm n (reflectedRow n v) (reflectedRow n u) = star (contactForm n u v) := by
  change contactForm n ((timeMove 1).row (mirrorRow n v)) ((timeMove 1).row (mirrorRow n u)) = _
  rw [contact_move _ _ e,contact_flip,contact_mirror _ _ e,neg_neg]

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/WickSymmetry.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
open CliffordAlgebra
variable (z : ℂ) (u v : Test (Slot n)) (p : Bra (Slot n))

theorem delete_move (τ : Move n) (e : Even n.space) :
    ExteriorAlgebra.map τ.row (contractLeft (contactForm n u) p) =
      contractLeft (contactForm n (τ.row u)) (ExteriorAlgebra.map τ.row p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [contractLeft_algebraMap,map_zero,AlgHom.commutes,contractLeft_algebraMap]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a t ha =>
    rw [contractLeft_ι_mul,map_sub,map_smul,map_mul,ha,map_mul]
    rw [show ExteriorAlgebra.map τ.row (ι _ t) = ι _ (τ.row t)
      from ExteriorAlgebra.map_apply_ι τ.row t,contractLeft_ι_mul,contact_move _ _ e]

theorem wick_move (τ : Move n) (e : Even n.space) :
    ExteriorAlgebra.map τ.row (wick n z p) = wick n z (ExteriorAlgebra.map τ.row p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,wick_one,map_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a t ha =>
    change ExteriorAlgebra.map τ.row (wick n z (gen t * a)) =
      wick n z (ExteriorAlgebra.map τ.row (gen t * a))
    rw [wick_left,map_sub,map_mul,map_smul,delete_move _ _ τ e,ha,map_mul,
      show ExteriorAlgebra.map τ.row (gen t) = gen (τ.row t) from ExteriorAlgebra.map_apply_ι _ _,
      wick_left]

theorem delete_mirror (e : Even n.space) :
    (liftReverse (mirrorRow n)).action (contractLeft (contactForm n u) p) =
      -contractRight ((liftReverse (mirrorRow n)).action p) (contactForm n (mirrorRow n u)) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [contractLeft_algebraMap,map_zero,Algebra.algebraMap_eq_smul_one,map_smulₛₗ,XuGap.Su2Construction.AntiLift.one,
      map_smul,LinearMap.smul_apply,contractRight_one,smul_zero,neg_zero]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,map_add,map_add,LinearMap.add_apply,neg_add]
  | ι_mul a t ha =>
    rw [contractLeft_ι_mul,map_sub,map_smulₛₗ,starRingEnd_apply,XuGap.Su2Construction.AntiLift.mul,XuGap.Su2Construction.AntiLift.mul,ha]
    have h : (liftReverse (mirrorRow n)).action (ι _ t) = ι _ (mirrorRow n t) :=
      (liftReverse _).letter t
    rw [h,contractRight_mul_ι,contact_mirror _ _ e,neg_smul,neg_mul]
    abel

theorem wick_mirror (e : Even n.space) :
    (liftReverse (mirrorRow n)).action (wick n z p) =
      wick n (star z) ((liftReverse (mirrorRow n)).action p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,wick_one,map_smulₛₗ,
      XuGap.Su2Construction.AntiLift.one,RingHom.id_apply]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a t ha =>
    change (liftReverse (mirrorRow n)).action (wick n z (gen t * a)) =
      wick n (star z) ((liftReverse (mirrorRow n)).action (gen t * a))
    rw [wick_left,map_sub,map_smulₛₗ,starRingEnd_apply,XuGap.Su2Construction.AntiLift.mul,XuGap.Su2Construction.AntiLift.mul,XuGap.Su2Construction.AntiLift.letter,
      delete_mirror _ _ e,ha,smul_neg,sub_neg_eq_add,wick_right]

theorem chart_move (τ : Move r.geometry.n) (P : SourcePolynomial r) :
    moveSource r τ (chart r z P) = chart r z (moveSource r τ P) :=
  funext fun _ => wick_move _ _ τ r.geometry.even

theorem chart_reflected (P : SourcePolynomial r) :
    reflected r (chart r z P) = chart r (star z) (reflected r P) := by
  have h : mirrorSource r (chart r z P) = chart r (star z) (mirrorSource r P) :=
    funext fun _ => wick_mirror _ _ r.geometry.even
  rw [reflected,timeShift,h,chart_move]
  rfl

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/WickExpansion.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
open CliffordAlgebra
variable {n : Shape} {k : ℕ}

theorem delete_positions (u : Test (Slot n)) (f : Fin (k+1) → Test (Slot n)) :
    contractLeft (contactForm n u) (blade f) =
      ∑ j, ((-1:ℂ)^j.val * contactForm n u (f j)) •
        blade (fun i => f (j.succAbove i)) := by
  induction k with
  | zero =>
    rw [blade_head,blade_nil,mul_one,Fin.sum_univ_one,blade_nil]
    change CliffordAlgebra.contractLeft (contactForm n u) (CliffordAlgebra.ι _ _) = _
    rw [contractLeft_ι,Algebra.algebraMap_eq_smul_one]
    simp
  | succ k ih =>
    rw [blade_head]
    change CliffordAlgebra.contractLeft (contactForm n u) (CliffordAlgebra.ι _ _ * _) = _
    rw [contractLeft_ι_mul,ih,Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.zero_succAbove]
    rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : j.succ.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)
    rw [blade_head (fun i => f (j.succ.succAbove i)),h]
    simp only [Fin.succ_succAbove_succ,Fin.val_succ,pow_succ,mul_neg_one,
      neg_mul,neg_smul,Algebra.mul_smul_comm]
    rfl

theorem wick_expansion (z : ℂ) (f : Fin (k+2) → Test (Slot n)) :
    wick n z (blade f) =
      gen (f 0) * wick n z (blade (fun j : Fin (k+1) => f j.succ)) -
        z • ∑ j : Fin (k+1), ((-1:ℂ)^j.val * contactForm n (f 0) (f j.succ)) •
          wick n z (blade (fun i => f (j.succAbove i).succ)) := by
  rw [blade_head,wick_step,delete_positions,map_sum]
  simp only [map_smul]

theorem wick_single (z : ℂ) (f : Fin 1 → Test (Slot n)) :
    wick n z (blade f) = blade f := by
  rw [blade_head,blade_nil,mul_one,wick_letter]

end Thermal.Su2Construction
end
end
