import LocalBounds.SpinGroup

/-!
# Contravariant action on smear directions and covariant action on momenta

The trace pairing identifies the action on momentum covectors already
used in the projection argument. Continuity is joint in both arguments.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

def Compose.spinPull (g : SL2) (x : D2.V) : D2.V :=
  cartesian ((g : Mat2)ᴴ * pauli x * (g : Mat2))

theorem Compose.pauli_pull (g : SL2) (x : D2.V) :
    pauli (spinPull g x) = (g : Mat2)ᴴ * pauli x * (g : Mat2) :=
  pauli_cartesian (Matrix.isHermitian_conjTranspose_mul_mul _ (pauli_hermitian x))

theorem Compose.spin_pull_one (x : D2.V) : spinPull 1 x = x := by
  apply pauli_injective
  rw [pauli_pull,SpecialLinearGroup.coe_one,conjTranspose_one,one_mul,mul_one]

theorem Compose.spin_pull_mul (h n : SL2) (x : D2.V) :
    spinPull (h*n) x = spinPull n (spinPull h x) := by
  apply pauli_injective
  simp only [pauli_pull,SpecialLinearGroup.coe_mul,conjTranspose_mul,Matrix.mul_assoc]

def Compose.spinTest (h : SL2) : D2.V ≃L[ℝ] D2.V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := spinPull h
      invFun := spinPull h⁻¹
      left_inv := fun x => by rw [← spin_pull_mul,mul_inv_cancel,spin_pull_one]
      right_inv := fun x => by rw [← spin_pull_mul,inv_mul_cancel,spin_pull_one]
      map_add' := by
        intro x y
        apply pauli_injective
        rw [pauli_pull,pauli_add,pauli_add,pauli_pull,pauli_pull,mul_add,add_mul]
      map_smul' := by
        intro r x
        apply pauli_injective
        simp only [pauli_pull,pauli_smul,RingHom.id_apply,mul_smul_comm,smul_mul_assoc] }

theorem Compose.pauli_test (h : SL2) (x : D2.V) :
    pauli (spinTest h x) = (h : Mat2)ᴴ * pauli x * (h : Mat2) :=
  pauli_pull h x

theorem Compose.spin_test_mul (h n : SL2) (x : D2.V) :
    spinTest (h*n) x = spinTest n (spinTest h x) :=
  spin_pull_mul h n x

theorem Compose.continuous_spin_test :
    Continuous (fun p : SL2 × D2.V => spinTest p.1 p.2) :=
  continuous_cartesian.comp
    (((spinMatrix.comp continuous_fst).matrix_conjTranspose.matrix_mul
      (continuous_pauli.comp continuous_snd)).matrix_mul (spinMatrix.comp continuous_fst))

theorem Compose.measurable_spin_test (x : D2.V) : Measurable (fun h => spinTest h x) :=
  (continuous_spin_test.comp (continuous_id.prodMk continuous_const)).measurable

theorem Compose.spin_dual_split (h : SL2) (x : D2.V) :
    dualAction (spinTest h) (Spectral.split x) =
      Spectral.split (cartesian ((h : Mat2) * pauli x * (h : Mat2)ᴴ)) := by
  apply freq_injective
  apply LinearMap.ext
  intro v
  rw [dual_action_value]
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [← pauli_pair,← pauli_pair,pauli_test,
    pauli_cartesian (Matrix.isHermitian_mul_mul_conjTranspose _ (pauli_hermitian x))]
  rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem Compose.continuous_spin_dual :
    Continuous (fun p : SL2 × Four => dualAction (spinTest p.1) p.2) := by
  have key (h : SL2) (p : Four) : dualAction (spinTest h) p =
      Spectral.split (cartesian ((h : Mat2) * pauli (merge p) * (h : Mat2)ᴴ)) := by
    simpa only [split_four] using spin_dual_split h (merge p)
  simp only [key]
  exact Spectral.split.continuous.comp (continuous_cartesian.comp
    (((spinMatrix.comp continuous_fst).matrix_mul
      (continuous_pauli.comp (merge.continuous.comp continuous_snd))).matrix_mul
        (spinMatrix.comp continuous_fst).matrix_conjTranspose))

theorem Compose.spin_dual_one (p : Four) : dualAction (spinTest 1) p = p := by
  apply freq_injective
  apply LinearMap.ext
  intro v
  rw [dual_action_value]
  exact congrArg (nullFreq p) (spin_pull_one v)

theorem Compose.spin_dual_mul (h n : SL2) (p : Four) :
    dualAction (spinTest (h*n)) p =
      dualAction (spinTest h) (dualAction (spinTest n) p) := by
  apply freq_injective
  apply LinearMap.ext
  intro v
  simp only [dual_action_value,spin_test_mul]

theorem Compose.pauli_conjugate_det (h : SL2) (A : Mat2) :
    ((h : Mat2) * A * (h : Mat2)ᴴ).det = A.det := by
  rw [det_mul,det_mul,det_conjTranspose,SpecialLinearGroup.det_coe,star_one,one_mul,mul_one]


theorem Compose.split_spatial_sq (x : D2.V) :
    ‖(Spectral.split x).2‖^2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_succ]
  change x 1 * x 1 + ∑ i : Fin 2, x i.succ.succ * x i.succ.succ = _
  rw [Fin.sum_univ_two]
  change x 1 * x 1 + (x 2 * x 2 + x 3 * x 3) = _
  ring

theorem Compose.det_split (x : D2.V) : (pauli x).det =
    (((Spectral.split x).1 ^ 2 - ‖(Spectral.split x).2‖ ^ 2 : ℝ) : ℂ) := by
  rw [pauli_det,split_spatial_sq]
  change _ = ((x 0 ^ 2 - _ : ℝ) : ℂ)
  push_cast
  ring

theorem Compose.spin_mass (h : SL2) (p : Four) :
    (dualAction (spinTest h) p).1 ^ 2 - ‖(dualAction (spinTest h) p).2‖ ^ 2 =
      p.1 ^ 2 - ‖p.2‖ ^ 2 := by
  have eq (x : D2.V) : (dualAction (spinTest h) (Spectral.split x)).1 ^ 2 -
      ‖(dualAction (spinTest h) (Spectral.split x)).2‖ ^ 2 =
      (Spectral.split x).1 ^ 2 - ‖(Spectral.split x).2‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [spin_dual_split,← det_split,← det_split,pauli_cartesian
      (Matrix.isHermitian_mul_mul_conjTranspose _ (pauli_hermitian x)),pauli_conjugate_det]
  simpa only [split_four] using eq (merge p)

#print axioms XuGap.Compose.pauli_pull
#print axioms XuGap.Compose.spin_pull_one
#print axioms XuGap.Compose.spin_pull_mul
#print axioms XuGap.Compose.pauli_test
#print axioms XuGap.Compose.spin_test_mul
#print axioms XuGap.Compose.continuous_spin_test
#print axioms XuGap.Compose.measurable_spin_test
#print axioms XuGap.Compose.spin_dual_split
#print axioms XuGap.Compose.continuous_spin_dual
#print axioms XuGap.Compose.spin_dual_one
#print axioms XuGap.Compose.spin_dual_mul
#print axioms XuGap.Compose.pauli_conjugate_det
#print axioms XuGap.Compose.split_spatial_sq
#print axioms XuGap.Compose.det_split
#print axioms XuGap.Compose.spin_mass
end XuGap
