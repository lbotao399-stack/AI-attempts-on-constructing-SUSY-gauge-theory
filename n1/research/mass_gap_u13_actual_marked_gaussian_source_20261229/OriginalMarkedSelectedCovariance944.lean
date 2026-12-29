import XuGap.OriginalMarkedCovarianceCap944

/-! Original Integration §3 real comparison covariance is
(y/a0) C[I,I] on the SAME selected physical coordinate roster.
Principal compression by the injective selected roster preserves
positive definiteness and the common covariance cap. The original
transported covariance and selection identity remain source inputs. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem originalSelectedCovariancePD944 (C:Matrix ι ι ℝ) (hC:C.PosDef)
    (e:κ↪ι) : (C.submatrix e e).PosDef := by
  let B:Matrix ι κ ℝ:=(1:Matrix ι ι ℝ).submatrix id e
  have hB:Function.Injective B.mulVec:=by
    intro x y hxy
    ext i
    have eq (z:κ→ℝ):(B*ᵥz) (e i)=z i:=by
      simp [B,Matrix.mulVec,dotProduct,Matrix.one_apply,e.injective.eq_iff]
    have h:=congrFun hxy (e i)
    rw [eq x,eq y] at h
    exact h
  have h:=hC.conjTranspose_mul_mul_same hB
  have eq:Bᴴ*C*B=C.submatrix e e:=by
    dsimp [B]
    simp only [conjTranspose_submatrix,conjTranspose_one]
    conv_rhs => rw [(by simp : C=1*C*1)]
    rw [Matrix.submatrix_mul (he₂ := Function.bijective_id),Matrix.submatrix_mul (he₂ := Function.bijective_id),Matrix.submatrix_id_id]
  rwa [eq] at h

theorem originalSelectedCovarianceCap944 (C:Matrix ι ι ℝ) {K:ℝ}
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef) (e:κ↪ι) :
    (K • (1:Matrix κ κ ℝ)-C.submatrix e e).PosSemidef := by
  have h:=hcap.submatrix e
  have eq:(K • (1:Matrix ι ι ℝ)-C).submatrix e e=K • (1:Matrix κ κ ℝ)-C.submatrix e e:=by
    ext i j
    by_cases h:i=j
    · subst j; simp [Matrix.one_apply,Matrix.submatrix_apply]
    · simp [Matrix.one_apply,Matrix.submatrix_apply,h,e.injective.eq_iff]
  rwa [eq] at h

omit [DecidableEq κ] in
theorem originalPositiveCovarianceScale944 {C:Matrix κ κ ℝ} (hC:C.PosDef) {r:ℝ} (hr:0<r) :
    (r • C).PosDef := by
  constructor
  · change star (r • C)=r • C
    have h:star C=C:=hC.1
    rw [star_smul,star_trivial,h]
  · intro z hz
    rw [smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
    exact mul_pos hr (hC.2 z hz)

theorem originalSelectedRealCovariance944 (C:Matrix ι ι ℝ) {K y a0:ℝ}
    (hC:C.PosDef) (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (hy:0<y) (ha:0<a0) (e:κ↪ι) :
    let D:=(y/a0) • C.submatrix e e
    D.PosDef ∧ (((y/a0)*K) • (1:Matrix κ κ ℝ)-D).PosSemidef ∧
    D⁻¹.PosDef ∧ D⁻¹*D=1 := by
  let D:=(y/a0) • C.submatrix e e
  have hd:D.PosDef:=originalPositiveCovarianceScale944 (originalSelectedCovariancePD944 C hC e) (div_pos hy ha)
  have hcap':(((y/a0)*K) • (1:Matrix κ κ ℝ)-D).PosSemidef:=by
    have h:=originalPosSemidefScalar944 (originalSelectedCovarianceCap944 C hcap e) (div_pos hy ha).le
    simpa [D,smul_sub,smul_smul] using h
  exact ⟨hd,hcap',hd.inv,Matrix.nonsing_inv_mul D (hd.det_pos.ne'.isUnit)⟩


/-- Same selected physical real covariance, retaining every actual
endpoint multiplicity. This is the literal finite source ratio
used before estimating the original assigned flags. -/
theorem originalSelectedEndpointGaussian944 {γ:Type} [Fintype γ]
    (C:Matrix ι ι ℝ) {K y a0 D:ℝ}
    (hK:0<K) (hC:C.PosDef) (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (hy:0<y) (ha:0<a0) (e:κ↪ι)
    (d:γ→κ→ℝ) (x:γ→ℝ) (hd:∀ g i,0≤d g i) (hx:∀ g,0≤x g)
    (hD:∀ g,∑ i,d g i≤D)
    (hsmall:∀ i,16*(∑ g,d g i*x g)≤1/(2*((y/a0)*K))) :
    let Csel:=(y/a0) • C.submatrix e e
    let Q:=Csel⁻¹
    let T:=diagonal (fun i=>16*(∑ g,d g i*x g))
    (∫ z:κ→ℝ,Real.exp (-originalRealQuadratic944 (Q-T) z/2))/
      (∫ z:κ→ℝ,Real.exp (-originalRealQuadratic944 Q z/2)) ≤
      Real.exp (16*((y/a0)*K)*D*(∑ g,x g)) := by
  obtain ⟨_,hcap',hq,hqC⟩:=originalSelectedRealCovariance944 C hC hcap hy ha e
  exact originalActualEndpointGaussian944 _ _ (mul_pos (div_pos hy ha) hK)
    hq hqC hcap' d x hd hx hD hsmall

#print axioms originalSelectedEndpointGaussian944

#print axioms originalSelectedCovariancePD944
#print axioms originalSelectedCovarianceCap944
#print axioms originalPositiveCovarianceScale944
#print axioms originalSelectedRealCovariance944
end
end XuGap
