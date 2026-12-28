import XuGap.VacuumMotion
import XuGap.RestSpace

/-!
# Adapted spatial axes and the expanding null component
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type*} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} (R : Spatial ≃ₗᵢ[ℝ] Spatial)

theorem jointVector_square (p : FourMomentum) :
    ‖jointVector p‖^2 = ‖p.1‖^2 + ‖p.2‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
  rfl

def spatialAxes : Momentum ≃ₗᵢ[ℝ] Momentum where
  toFun k := jointVector (spatialTurn R (splitPosition k))
  invFun k := jointVector (spatialTurn R.symm (splitPosition k))
  left_inv k := by
    dsimp only
    rw [split_jointVector]
    simp only [spatialTurn,LinearIsometryEquiv.symm_apply_apply,Prod.mk.eta,jointVector_split]
  right_inv k := by
    dsimp only
    rw [split_jointVector]
    simp only [spatialTurn,LinearIsometryEquiv.apply_symm_apply,Prod.mk.eta,jointVector_split]
  map_add' x y := by
    rw [← map_add]
    apply congrArg jointVector
    have hs : splitPosition (x+y) = splitPosition x + splitPosition y := rfl
    simp only [hs,spatialTurn,Prod.fst_add,Prod.snd_add,map_add]
    rfl
  map_smul' c k := by
    change jointVector _ = c • jointVector _
    rw [← map_smul]
    apply congrArg jointVector
    have hs : splitPosition (c • k) = c • splitPosition k := rfl
    simp only [hs,spatialTurn,Prod.smul_fst,Prod.smul_snd,map_smul]
    rfl
  norm_map' k := by
    change ‖jointVector (spatialTurn R (splitPosition k))‖ = ‖k‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := jointVector_square (splitPosition k)
    rw [jointVector_split] at h
    rw [jointVector_square,h,spatialTurn,LinearIsometryEquiv.norm_map]

theorem spatialAxes_joint (p : FourMomentum) :
    spatialAxes R (jointVector p) = jointVector (spatialTurn R p) := by
  change jointVector (spatialTurn R (splitPosition (jointVector p))) = _
  rw [split_jointVector]

theorem spatialAxes_time (k : Momentum) : spatialAxes R k 0 = k 0 := rfl

theorem spatialAxes_interior (E : ℝ) (p : FourMomentum) :
    spatialAxes R (jointVector p) ∈ timelikeCut E ↔ jointVector p ∈ timelikeCut E := by
  have h (k : Momentum) : k ∈ timelikeCut E ↔
      0 ≤ k 0 ∧ k 0 ≤ E ∧ 0 < massPolynomial k := by
    simp only [timelikeCut,mem_setOf_eq,massPolynomial,sub_pos]
  rw [h,h,spatialAxes_time,spatialAxes_joint,jointVector_mass,jointVector_mass,
    spatialTurn,LinearIsometryEquiv.norm_map]

theorem forward_rapidity (E : ℝ) (p : FourMomentum) :
    forwardBoost E (jointVector p) = rapidityMap pole E p := by
  have h : ⟪p.2,pole⟫_ℝ = p.2 2 := by simp [pole]
  apply Prod.ext
  · simp only [forwardBoost,boostTime,rapidityMap,h]
    change ((p.1+p.2 2)/E + E*(p.1-p.2 2))/2 = _
    ring
  ext i
  simp only [forwardBoost,rapidityMap,h,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases i
  · simp [pole,EuclideanSpace.single_apply]; rfl
  · simp [pole,EuclideanSpace.single_apply]; rfl
  · change ((p.1+p.2 2)/E - E*(p.1-p.2 2))/2 =
      p.2 2 + (((p.1+p.2 2)/E-E*(p.1-p.2 2))/2-p.2 2) * pole 2
    rw [show pole 2 = 1 by simp [pole]]
    ring

#print axioms XuGap.jointVector_square
#print axioms XuGap.spatialAxes_joint
#print axioms XuGap.spatialAxes_time
#print axioms XuGap.spatialAxes_interior
#print axioms XuGap.forward_rapidity

end XuGap
