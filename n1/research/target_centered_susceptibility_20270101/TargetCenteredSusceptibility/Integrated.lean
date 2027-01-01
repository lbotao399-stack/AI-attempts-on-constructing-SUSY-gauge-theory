import TargetCenteredSusceptibility.Gaussian

/-! Coefficient integrals at fixed bare coupling in one finite volume. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativeJets
open Paper DoubledMassTarget Matrix MeasureTheory Polynomial
open scoped BigOperators
noncomputable section
variable {N : ℕ+}

def nativeA (U : GaugeField (N*2)) : FieldOp N :=
  onSpin chargeConj * actualD U

def nativeB (U : GaugeField (N*2)) (center : Bool) : FieldOp N :=
  if center then onSpin chargeConj * (1-actualD U) else onSpin chargeConj

theorem centered_affine (U : GaugeField (N*2)) (t : ℂ) :
    nativeA U+t • nativeB U true = onSpin chargeConj*centeredD (actualD U) t := by
  simp only [nativeA,nativeB,if_true,centeredD,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_one,Matrix.mul_sub,smul_sub,sub_smul,one_smul]
  module

theorem additive_affine (U : GaugeField (N*2)) (t : ℂ) :
    nativeA U+t • nativeB U false = onSpin chargeConj*(actualD U+t • 1) := by
  simp [nativeA,nativeB,Matrix.mul_add]

/-- Every coefficient uses the same bare coupling, cutoff and zero-mass vacuum. -/
def jetDensity (β : ℝ) (c : SU2 → ℝ) (center : Bool) (j : ℕ)
    (U : GaugeField (N*2)) : ℂ :=
  (wilsonWeight β c U:ℂ) * berezin (gaussian (nativeA U) *
    (quad (nativeB U center))^j)/(j.factorial:ℂ)

def nativePoly (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (center : Bool) : ℂ[X] :=
  ∑ j ∈ Finset.range (Fintype.card (Component N)+1),
    C ((∫ U, jetDensity β c center j U ∂gaugeMeasure (N*2))/vacuumZ N β c)*X^j

theorem native_coeff (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (center : Bool) (j : ℕ)
    (hj : j ≤ Fintype.card (Component N)) :
    (nativePoly N β c center).coeff j =
    (∫ U, jetDensity β c center j U ∂gaugeMeasure (N*2))/vacuumZ N β c := by
  rw [nativePoly,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,
    Finset.mem_range,Nat.lt_succ_of_le hj,ite_true]

theorem native_eval (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (center : Bool) (t : ℂ)
    (hi : ∀ j ≤ Fintype.card (Component N),
      Integrable (jetDensity (N:=N) β c center j) (gaugeMeasure (N*2))) :
    (nativePoly N β c center).eval t =
      (∫ U : GaugeField (N*2), (wilsonWeight β c U:ℂ) *
        berezin (gaussian (nativeA U+t • nativeB U center)) ∂gaugeMeasure (N*2)) /
        vacuumZ N β c := by
  rw [nativePoly,eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  have he : ∀ U : GaugeField (N*2), (wilsonWeight β c U:ℂ) *
        berezin (gaussian (nativeA U+t • nativeB U center)) =
        ∑ j ∈ Finset.range (Fintype.card (Component N)+1), t^j * jetDensity β c center j U := by
    intro U
    rw [← point_eval,pointPoly,eval_finsetSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eval_mul,eval_C,eval_pow,eval_X,jetDensity]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j hj => (hi j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _)]
  simp only [integral_const_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem component_card_two (N : ℕ+) : 2 ≤ Fintype.card (Component N) := by
  simp only [Component,Fintype.card_prod,Fintype.card_fin]
  have h : 0 < Fintype.card (Lattice N) := Fintype.card_pos
  omega

theorem raw_first_coeff (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :
    (nativePoly N β c false).coeff 1 = rawAddFirst N β c := by
  rw [native_coeff _ _ _ _ _ (le_trans (by decide : 1 ≤ 2) (component_card_two N))]
  unfold rawAddFirst latticeIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [] with U
  simp [jetDensity,nativeA,nativeB,actualD,raw_mark_eq]

theorem raw_second_coeff (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :
    (nativePoly N β c false).coeff 2 = rawAddSecond N β c := by
  rw [native_coeff _ _ _ _ _ (component_card_two N)]
  unfold rawAddSecond latticeIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [] with U
  simp [jetDensity,nativeA,nativeB,actualD,raw_mark_eq,map_smul,smul_eq_mul]
  ring

theorem center_second_coeff (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :
    (nativePoly N β c true).coeff 2 = actualCenterSecond N β c := by
  rw [native_coeff _ _ _ _ _ (component_card_two N)]
  unfold actualCenterSecond latticeIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [] with U
  simp [jetDensity,nativeA,nativeB,actualD,map_smul,smul_eq_mul]
  ring

theorem center_eval (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (t : ℂ)
    (hi : ∀ j ≤ Fintype.card (Component N),
      Integrable (jetDensity (N:=N) β c true j) (gaugeMeasure (N*2))) :
    (nativePoly N β c true).eval t = actualCenterPartition N β c t := by
  rw [native_eval _ _ _ _ _ hi]
  simp_rw [centered_affine]
  rfl

end
end DoubledMassNativeJets
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.nativeA
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.nativeB
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.centered_affine
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.additive_affine
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.jetDensity
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.nativePoly
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.native_coeff
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.native_eval
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.component_card_two
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.raw_first_coeff
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.raw_second_coeff
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.center_second_coeff
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.center_eval
