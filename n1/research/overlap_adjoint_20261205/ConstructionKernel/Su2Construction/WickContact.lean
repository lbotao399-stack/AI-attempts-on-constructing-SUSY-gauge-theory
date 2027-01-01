import Su2Construction.WickRule
import Su2Construction.TimePair

/-! The contact is the true mass-one two-letter integral in the
same global orientation. This proves its covariance and sharp bound. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable (u v : Test (Slot n))

omit [NeZero n] in
theorem contact_site (i j : Slot n) :
    contactForm n (Pi.single i 1) (Pi.single j 1) =
      if i.1 = j.1 ∧ i.2.2 = j.2.2 then chargeSpin i.2.1 j.2.1 else 0 := by
  rw [contact_read,inverse_charge,Matrix.single_one_vecMul,dotProduct_single_one]
  rfl

theorem contact_field (U : Config n) (e : Even n) {β : ℝ} (h : gaugeDensity β U ≠ 0) :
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

theorem contact_length (e : Even n) :
    ‖contactForm n u v‖ ≤ len u * len v := by
  have ha : gaugeDensity 0 (1:Config n) ≠ 0 := (ActualU2GaugeMass.identity_gauge_positive 0).ne'
  have h := WardGram.absolute 0 1 1 ![u,v] e ha zero_le_one le_rfl
  rw [contact_field _ _ _ e ha,Fin.prod_univ_two] at h
  exact h

theorem contact_move (e : Even n) (τ : Move n) :
    contactForm n (τ.row u) (τ.row v) = contactForm n u v := by
  have ha : gaugeDensity 0 (1:Config n) ≠ 0 := (ActualU2GaugeMass.identity_gauge_positive 0).ne'
  have hb : gaugeDensity 0 (τ.cfg 1) ≠ 0 := by rw [τ.density_cfg]; exact ha
  have h := τ.source_factor 1 ha 1 ![u,v]
  have hw : (fun j : Fin 2 => τ.row (![u,v] j)) = ![τ.row u,τ.row v] := by
    funext j
    fin_cases j <;> rfl
  rw [hw,τ.det_one 1 e ha,mul_one,contact_field _ _ _ e ha,contact_field _ _ _ e hb] at h
  exact h

theorem contact_mirror (e : Even n) :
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

theorem contact_reflected (e : Even n) :
    contactForm n (reflectedRow n v) (reflectedRow n u) = star (contactForm n u v) := by
  change contactForm n ((timeMove 1).row (mirrorRow n v)) ((timeMove 1).row (mirrorRow n u)) = _
  rw [contact_move _ _ e,contact_flip,contact_mirror _ _ e,neg_neg]

end XuGap.Su2Construction
end
