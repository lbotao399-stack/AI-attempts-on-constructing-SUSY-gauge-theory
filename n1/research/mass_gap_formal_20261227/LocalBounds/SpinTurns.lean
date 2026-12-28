import LocalBounds.SpinRotation
import LocalBounds.PauliBoost

/-!
# Spatial action of the rotation subgroup

On the unitary subgroup the test action is the inverse momentum
action. Time is fixed, so invariance of the Minkowski form gives a
real linear isometry on space. The first-column formula proves that
the reference axis reaches every unit vector.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 335000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

def Compose.rotateFour (g : SU2) := dualAction (spinTest g.val)

theorem Compose.rotate_four_apply (g : SU2) (p : Four) :
    rotateFour g p = Spectral.split (spinTest (g⁻¹).val (merge p)) := by
  have h := spin_dual_split g.val (merge p)
  rw [split_four] at h
  refine h.trans (congrArg Spectral.split ?_)
  apply pauli_injective
  rw [pauli_cartesian (Matrix.isHermitian_mul_mul_conjTranspose _ (pauli_hermitian _)),
    pauli_test,rotation_star g,rotation_star (g⁻¹)]
  change _ = (↑((g.val⁻¹)⁻¹ : SL2) : Mat2) * pauli (merge p) * ((g.val⁻¹ : SL2) : Mat2)
  rw [inv_inv]

theorem Compose.rotate_one (p : Four) : rotateFour 1 p = p :=
  spin_dual_one p

theorem Compose.rotate_mul (g h : SU2) (p : Four) :
    rotateFour (g*h) p = rotateFour g (rotateFour h p) :=
  spin_dual_mul g.val h.val p

theorem Compose.rotate_add (g : SU2) (p q : Four) :
    rotateFour g (p+q) = rotateFour g p + rotateFour g q := by
  simp only [rotate_four_apply,map_add]

theorem Compose.rotate_smul (g : SU2) (r : ℝ) (p : Four) :
    rotateFour g (r • p) = r • rotateFour g p := by
  simp only [rotate_four_apply,map_smul]

theorem Compose.rotate_time (g : SU2) (p : Four) : (rotateFour g p).1 = p.1 := by
  have e : spinTest g.val (merge (1,0)) = merge (1,0) := by
    apply pauli_injective
    rw [pauli_test,pauli_time,mul_one,rotation_unitary]
  have read (x : Four) : nullFreq x (merge (1,0)) = x.1 := by
    change Spectral.pair x (Spectral.split (merge (1,0))) = _
    rw [split_four]
    change x.1 * 1 + ⟪(0:Spatial),x.2⟫_ℝ = _
    simp
  rw [← read (rotateFour g p),← read p,rotateFour,dual_action_value,e]

theorem Compose.rotate_norm (g : SU2) (p : Four) : ‖(rotateFour g p).2‖ = ‖p.2‖ := by
  have eq : (rotateFour g p).1 ^ 2 - ‖(rotateFour g p).2‖ ^ 2 = p.1 ^ 2 - ‖p.2‖ ^ 2 :=
    spin_mass g.val p
  rw [rotate_time] at eq
  nlinarith [norm_nonneg (rotateFour g p).2,norm_nonneg p.2]

theorem Compose.rotate_vector (g : SU2) (p : Spatial) :
    ((0:ℝ),(rotateFour g (0,p)).2) = rotateFour g (0,p) :=
  Prod.ext (rotate_time g (0,p)).symm rfl

def Compose.rotate (g : SU2) : Spatial ≃ₗᵢ[ℝ] Spatial where
  toLinearEquiv :=
    { toFun := fun p => (rotateFour g (0,p)).2
      invFun := fun p => (rotateFour g⁻¹ (0,p)).2
      left_inv := fun p => by
        change (rotateFour g⁻¹ (0,(rotateFour g (0,p)).2)).2 = p
        rw [rotate_vector,← rotate_mul,inv_mul_cancel,rotate_one]
      right_inv := fun p => by
        change (rotateFour g (0,(rotateFour g⁻¹ (0,p)).2)).2 = p
        rw [rotate_vector,← rotate_mul,mul_inv_cancel,rotate_one]
      map_add' := by
        intro p q
        change (rotateFour g (0,p+q)).2 = _
        rw [show ((0:ℝ),p+q) = (0,p)+(0,q) by simp,rotate_add]
        rfl
      map_smul' := by
        intro c p
        change (rotateFour g (0,c • p)).2 = _
        rw [show ((0:ℝ),c • p) = c • ((0:ℝ),p) by simp,rotate_smul]
        rfl }
  norm_map' p := rotate_norm g (0,p)

theorem Compose.rotate_snd (g : SU2) (p : Spatial) :
    rotate g p = (rotateFour g (0,p)).2 := rfl

theorem Compose.rotate_inv (g : SU2) : (rotate g).symm = rotate g⁻¹ := by
  apply LinearIsometryEquiv.ext
  intro p
  rfl

theorem Compose.rotate_action (g h : SU2) (p : Spatial) :
    rotate (g*h) p = rotate g (rotate h p) := by
  change (rotateFour (g*h) (0,p)).2 = (rotateFour g (0,(rotateFour h (0,p)).2)).2
  rw [rotate_vector,rotate_mul]

theorem Compose.rotate_turn (g : SU2) (p : Four) : rotateFour g p = turn (rotate g) p := by
  have time : rotateFour g (p.1,0) = (p.1,0) := by
    refine Prod.ext (rotate_time g _) (norm_eq_zero.mp ?_)
    rw [rotate_norm,norm_zero]
  have eq := rotate_add g (p.1,0) (0,p.2)
  rw [time,show ((p.1,0)+(0,p.2) : Four) = p by ext <;> simp,← rotate_vector] at eq
  rw [eq]
  exact Prod.ext (add_zero _) (zero_add _)

theorem Compose.rotate_continuous : Continuous (fun p : SU2 × Spatial => rotate p.1 p.2) := by
  have h : Continuous (fun p : SU2 × Spatial => (p.1.val, ((0:ℝ),p.2))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)
  simp only [rotate_snd]
  exact (continuous_spin_dual.comp h).snd

theorem Compose.rotate_test (g : SU2) (p : Four) :
    Spectral.split (spinTest g.val (merge p)) = turn (rotate g).symm p := by
  have h := rotate_four_apply g⁻¹ p
  rw [inv_inv] at h
  rw [rotate_inv]
  exact h.symm.trans (rotate_turn g⁻¹ p)

theorem Compose.rotate_axis (p : Spatial) (hp : ‖p‖ = 1) :
    ∃ g : SU2, rotate g (EuclideanSpace.single 2 1) = p := by
  have hn : ((1:ℝ),p) ∈ nullPart :=
    ⟨fun h => (show (1:ℝ) ≠ 0 by norm_num) (congrArg Prod.fst h),hp⟩
  obtain ⟨g,hg⟩ := spin_orbit ⟨(1,p),hn⟩
  change dualAction (spinTest g) pole.val = (1,p) at hg
  rw [spin_column] at hg
  have hc : Complex.normSq ((g : Mat2) 0 0) + Complex.normSq ((g : Mat2) 1 0) = 1 :=
    congrArg Prod.fst hg
  obtain ⟨u,ha,hb⟩ := rotation_column_exists _ _ hc
  refine ⟨u,?_⟩
  have e : rotateFour u pole.val = (1,p) := by
    rw [rotateFour,spin_column,ha,hb]
    exact hg
  have axis : pole.val.2 = EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i
    · change (0 : ℝ) = (EuclideanSpace.single (2:Fin 3) (1:ℝ)) 0
      simp [EuclideanSpace.single_apply]
    · change (0 : ℝ) = (EuclideanSpace.single (2:Fin 3) (1:ℝ)) 1
      simp [EuclideanSpace.single_apply]
    · change (1 : ℝ) = (EuclideanSpace.single (2:Fin 3) (1:ℝ)) 2
      simp [EuclideanSpace.single_apply]
  rw [rotate_turn] at e
  have ed : rotate u pole.val.2 = p := congrArg Prod.snd e
  rwa [axis] at ed

#print axioms XuGap.Compose.rotate_four_apply
#print axioms XuGap.Compose.rotate_one
#print axioms XuGap.Compose.rotate_mul
#print axioms XuGap.Compose.rotate_add
#print axioms XuGap.Compose.rotate_smul
#print axioms XuGap.Compose.rotate_time
#print axioms XuGap.Compose.rotate_norm
#print axioms XuGap.Compose.rotate_vector
#print axioms XuGap.Compose.rotate_snd
#print axioms XuGap.Compose.rotate_inv
#print axioms XuGap.Compose.rotate_action
#print axioms XuGap.Compose.rotate_turn
#print axioms XuGap.Compose.rotate_continuous
#print axioms XuGap.Compose.rotate_test
#print axioms XuGap.Compose.rotate_axis
end XuGap
