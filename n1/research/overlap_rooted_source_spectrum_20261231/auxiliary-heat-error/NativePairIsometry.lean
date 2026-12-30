import NativePairDiagonalHeat
import PairNormObstruction

/-! The all-pair coordinate ket is an isometric subspace of the actual
full native bit-Fock space, with its genuine CAR orientation signs.
This binds the coefficient norm lower and upper estimates to the
literal full Fock column norm, not an arbitrary chosen coefficient norm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.Heat
open Matrix TwistedVacuum NormedSpace ActualHeatPairCoefficient432
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev NativeKet (J:Type) [Fintype J] := EuclideanSpace ℂ (PairState J)

def nativeL2Column (o:Pattern J) : NativeKet J :=
  (WithLp.equiv 2 (PairState J→ℂ)).symm (nativePairColumn o)

theorem nativeL2Column_exact (o:Pattern J) :
    nativeL2Column o=
      phaseOf (pairedSlots o) • (EuclideanSpace.basisFun (PairState J) ℂ) (pairState o) := by
  ext s
  simp [nativeL2Column,nativePairColumn_exact,EuclideanSpace.basisFun_apply]

theorem nativeL2Column_orthonormal : Orthonormal ℂ (nativeL2Column (J:=J)) := by
  classical
  rw [orthonormal_iff_ite]
  intro o p
  simp only [nativeL2Column_exact,inner_smul_left,inner_smul_right,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (PairState J) ℂ).orthonormal,
    pairState_injective.eq_iff]
  by_cases h:o=p
  · subst p
    have hz : star (phaseOf (pairedSlots o))*phaseOf (pairedSlots o)=1 := by
      change (starRingEnd ℂ) (phaseOf (pairedSlots o))*phaseOf (pairedSlots o)=1
      rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,phase_norm]
      norm_num
    simpa [mul_comm] using hz
  · simp [h]

def nativeEmbeddingLinear : PairKet J→ₗ[ℂ]NativeKet J where
  toFun x:=∑ o,x o•nativeL2Column o
  map_add' x y:=by
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x:=by
    simp [PiLp.smul_apply,smul_smul,Finset.smul_sum]

theorem nativeEmbeddingLinear_norm (x:PairKet J) :
    ‖nativeEmbeddingLinear x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@norm_sq_eq_re_inner ℂ (NativeKet J),EuclideanSpace.norm_sq_eq]
  change Complex.re ⟪∑ o,x o•nativeL2Column o,∑ o,x o•nativeL2Column o⟫_ℂ = _
  rw [nativeL2Column_orthonormal.inner_sum]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

def nativeEmbedding : PairKet J→ₗᵢ[ℂ]NativeKet J :=
  ⟨nativeEmbeddingLinear,nativeEmbeddingLinear_norm⟩

theorem nativeEmbedding_sum (x:PairKet J) :
    nativeEmbedding x=∑ o,x o•nativeL2Column o :=rfl

theorem nativeEmbedding_basis (o:Pattern J) :
    nativeEmbedding ((EuclideanSpace.basisFun (Pattern J) ℂ) o)=nativeL2Column o := by
  rw [nativeEmbedding_sum]
  classical
  rw [Finset.sum_eq_single o]
  · simp [EuclideanSpace.basisFun_apply]
  · intro p _ hp
    simp [EuclideanSpace.basisFun_apply,hp]
  · simp

def nativeOccupied (lam:J→ℝ) : NativeKet J := nativeL2Column (positivePattern lam)

theorem nativeOccupied_image (lam:J→ℝ) :
    nativeEmbedding (occupiedKet lam)=nativeOccupied lam := nativeEmbedding_basis _

def nativeExtracted (lam:J→ℝ) (u:ℝ) : NativeKet J :=
  ∑ o,(Real.exp (-u*mismatch lam o):ℂ)•nativeL2Column o

theorem nativeExtracted_image (lam:J→ℝ) (u:ℝ) :
    nativeEmbedding (extractedHeat lam u)=nativeExtracted lam u := by
  rw [nativeEmbedding_sum]
  rfl

theorem native_heat_image (lam:J→ℝ) (u:ℝ) :
    (WithLp.equiv 2 (PairState J→ℂ)).symm
      (exp ((u:ℂ)•many (diagonal (fun i : PairBit J=>(lam i.1:ℂ)))) *ᵥ nativeInitialPairKet)
      = (Real.exp (u*ActualHeatPairCoefficient432.plusEnergy lam):ℂ) • nativeExtracted lam u := by
  rw [native_heat_pairs_all]
  ext s
  simp [nativeExtracted,nativeL2Column,Finset.smul_sum]

theorem native_norm_exact (lam:J→ℝ) (u:ℝ) :
    ‖nativeExtracted lam u-nativeOccupied lam‖=‖extractedHeat lam u-occupiedKet lam‖ := by
  rw [←nativeExtracted_image,←nativeOccupied_image,←map_sub,nativeEmbedding.norm_map]

theorem native_occupied_unit (lam:J→ℝ) :
    ‖nativeOccupied lam‖=1 := by rw [←nativeOccupied_image,nativeEmbedding.norm_map,occupiedKet_norm]

theorem actual_native_whole_ket_lower {N : ℕ+} {U:Paper.GaugeField (N*2)}
    (h:Paper.Regular (Paper.fermionLinks U)) {u:ℝ} (hu:0≤u) :
    (6*N.val^4:ℝ)*Real.exp (-52*u)≤
      ‖nativeExtracted (actualLam h) u-nativeOccupied (actualLam h)‖^2 := by
  rw [native_norm_exact]
  exact actual_whole_ket_lower h hu

theorem actual_native_paired_product_error {N : ℕ+} {U:Paper.GaugeField (N*2)}
    (h:Paper.Regular (Paper.fermionLinks U)) {u:ℝ} (hu:0≤u) :
    ‖nativeExtracted (actualLam h) u-nativeOccupied (actualLam h)‖≤
      Real.exp ((6*N.val^4:ℝ)*Real.exp (-u))-1 := by
  rw [native_norm_exact]
  exact actual_paired_product_error h hu

#print axioms nativeL2Column_orthonormal
#print axioms nativeEmbedding
#print axioms native_heat_image
#print axioms native_norm_exact
#print axioms actual_native_whole_ket_lower
#print axioms actual_native_paired_product_error
end Step18Aux.Heat
