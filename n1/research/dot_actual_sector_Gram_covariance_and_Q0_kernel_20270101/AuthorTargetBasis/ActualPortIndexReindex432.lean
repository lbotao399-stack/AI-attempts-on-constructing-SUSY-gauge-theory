import YM.CF.Lattice.Overlap

/-! Finite index re-enumeration preserves the native safe Hermitian
class and its exact sign functional calculus. No matrix order changes. -/
namespace Paper
open YM YM.CF Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Matrix ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 800000
variable {n m:Type*}[Fintype n][DecidableEq n][Fintype m][DecidableEq m]
abbrev actualIndexReindex432 (e:m≃n):Op n≃ₐ[ℝ] Op m:=reindexAlgEquiv ℝ ℂ e.symm

theorem actualIndexReindexStar432 (e:m≃n)(A:Op n):
    actualIndexReindex432 e (star A)=star (actualIndexReindex432 e A):=rfl
theorem actualIndexReindexNonneg432 (e:m≃n)(A:Op n)(h:0≤A):
    0≤actualIndexReindex432 e A :=
  nonneg_iff_posSemidef.mpr ((nonneg_iff_posSemidef.mp h).submatrix e)
theorem actualIndexReindexLe432 (e:m≃n)(A B:Op n)(h:A≤B):
    actualIndexReindex432 e A≤actualIndexReindex432 e B :=
  sub_nonneg.mp ((map_sub (actualIndexReindex432 e) _ _ ▸ actualIndexReindexNonneg432 e (B-A) (sub_nonneg.mpr h)))

-- Same native safe characterization as the upstream fixed root transport.
private theorem actualIndexSafeSquare432 {n:Type*}[Fintype n][DecidableEq n](A:Op n):
    Safe A ↔ IsSelfAdjoint A ∧ ((1/2:ℝ) • 1 ≤ A*A) ∧ A*A ≤ (256:ℝ) • 1 := by
  constructor
  · intro h
    refine ⟨h.self,sq A ▸ h.margin, (op_le_norm_one (h.self.commute_iff h.self|>.mp (Commute.refl A))).trans ?_⟩
    gcongr
    exact (norm_mul_le ..).trans ((mul_le_mul h.bound h.bound (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  rintro ⟨hp,he,hz⟩
  refine ⟨hp,?_ ,(sq A).symm ▸ he⟩
  have hh : 0 ≤ A*A:= by nth_rw 1 [← hp.star_eq]; exact star_mul_self_nonneg A
  have hu: ‖A*A‖≤256:= (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num: (0:ℝ)≤256) hh).mpr (by rwa [Algebra.algebraMap_eq_smul_one])
  have hx := CStarRing.norm_star_mul_self (x:=A)
  rw [hp] at hx
  nlinarith [norm_nonneg A]

theorem actualIndexSafeReindex432 (e:m≃n)(A:Op n)(p:Safe A):Safe (actualIndexReindex432 e A):=by
  obtain ⟨hp,hx,hv⟩:=actualIndexSafeSquare432 A|>.mp p
  apply actualIndexSafeSquare432 _|>.mpr
  exact ⟨by rw [isSelfAdjoint_iff,← actualIndexReindexStar432,hp],by simpa only [map_smul,map_one,map_mul] using actualIndexReindexLe432 e _ _ hx,by simpa only [map_smul,map_one,map_mul] using actualIndexReindexLe432 e _ _ hv⟩

def actualIndexReindexUnitary432 (e:m≃n)(U:UNI n):UNI m :=
  ⟨actualIndexReindex432 e U.val,by constructor <;>
    rw [← actualIndexReindexStar432,← map_mul] <;>
    first | rw [U.property.1,map_one] | rw [U.property.2,map_one]⟩

theorem actualIndexReindexSpectral432 (e:m≃n)(U:UNI n)(d:n→ℝ):
    actualIndexReindex432 e (spectral U d)=spectral (actualIndexReindexUnitary432 e U) (d∘e) := by
  simp only [spectral,twist_formula,map_mul,actualIndexReindexStar432]
  change _ * actualIndexReindex432 e (Matrix.diagonal fun i => (d i:ℂ)) * _=
    _ * Matrix.diagonal (fun i => ((d∘e) i:ℂ)) * _
  congr 2
  ext i j
  by_cases h:i=j
  · subst j
    simp [actualIndexReindex432,Matrix.reindexAlgEquiv,Matrix.reindex_apply]
  simp [actualIndexReindex432,Matrix.reindexAlgEquiv,Matrix.reindex_apply,h,e.injective.ne h]

variable [Nonempty n][Nonempty m]
theorem actualIndexReindexPolarity432 (e:m≃n)(A:Op n)(h:Safe A):
    actualIndexReindex432 e (polarity A)=polarity (actualIndexReindex432 e A):=by
  obtain ⟨U,d,rfl⟩:=spectral_exists A h.self
  have h2:=actualIndexSafeReindex432 e (spectral U d) h
  rw [actualIndexReindexSpectral432] at h2
  rw [polarity_spectral U d h,actualIndexReindexSpectral432,actualIndexReindexSpectral432,polarity_spectral _ _ h2]
  rfl
end
end Paper
#print axioms Paper.actualIndexSafeReindex432
#print axioms Paper.actualIndexReindexPolarity432
