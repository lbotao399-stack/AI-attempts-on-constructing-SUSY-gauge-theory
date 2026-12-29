import XuGap.OriginalMarkedGaussianPhysical944

/-! Original Gaussian comparison covariance bound C≤K I implies
precision Q≥K⁻¹ I. For actual diagonal endpoint tilt
0≤T_ii≤(2K)⁻¹ this gives the exact half-precision condition
used in the preceding determinant theorem. The original common
selected covariance bound still needs native source registration. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem originalCovariancePrecisionFloor944 (C Q:Matrix ι ι ℝ) {K:ℝ}
    (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef) :
    (Q-(K⁻¹:ℝ) • (1:Matrix ι ι ℝ)).PosSemidef := by
  let U:Matrix ι ι ℝ:=hQ.1.eigenvectorUnitary
  let d:ι→ℝ:=hQ.1.eigenvalues
  have U1:star U*U=1:=unitary.coe_star_mul_self hQ.1.eigenvectorUnitary
  have U2:U*star U=1:=unitary.coe_mul_star_self hQ.1.eigenvectorUnitary
  have hd:star U*Q*U=diagonal d:=by
    simpa [U,d,Function.comp_def] using hQ.1.star_mul_self_mul_eq_diagonal
  have hCQ:diagonal d * (star U*C*U)=1:=by
    rw [←hd]
    calc
      _=star U*Q*(U*star U)*C*U:=by noncomm_ring
      _=star U*(Q*C)*U:=by rw [U2,mul_one]; noncomm_ring
      _=1:=by rw [hC,Matrix.mul_one,U1]
  have hp:∀ i,0<d i:=hQ.eigenvalues_pos
  have hD:diagonal d * diagonal (fun i=>(d i)⁻¹)=1:=by
    simp only [diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j
    · subst j; simp [(hp i).ne',Matrix.one_apply]
    · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  have hread:star U*C*U=diagonal (fun i=>(d i)⁻¹):=Matrix.right_inv_eq_right_inv hCQ hD
  have h:=hcap.conjTranspose_mul_mul_same U
  change (star U*(K • (1:Matrix ι ι ℝ)-C)*U).PosSemidef at h
  have he:star U*(K • (1:Matrix ι ι ℝ)-C)*U=K • (star U*U)-star U*C*U:=by
    rw [Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc]
  rw [he,U1,hread,←diagonal_one,←diagonal_smul,diagonal_sub] at h
  have hdu:∀ i, K⁻¹≤d i:=by
    intro i
    have a:=posSemidef_diagonal_iff.mp h i
    simp only [Pi.smul_apply,smul_eq_mul,mul_one] at a
    have b:(d i)⁻¹≤K:=by linarith
    rw [inv_eq_one_div] at b ⊢
    have c:1≤K*d i:=(div_le_iff₀ (hp i)).1 b
    exact (div_le_iff₀ hK).2 (by nlinarith)
  have hdiag:(diagonal (fun i=>d i-K⁻¹)).PosSemidef:=
    posSemidef_diagonal_iff.mpr fun i=>sub_nonneg.mpr (hdu i)
  have hback:=hdiag.mul_mul_conjTranspose_same U
  change (U*diagonal (fun i=>d i-K⁻¹)*star U).PosSemidef at hback
  have hde:diagonal (fun i=>d i-K⁻¹)=diagonal d-(K⁻¹:ℝ) • (1:Matrix ι ι ℝ):=by
    ext i j
    by_cases h:i=j
    · subst j; simp [Matrix.one_apply]
    · simp [Matrix.one_apply,Matrix.diagonal_apply,h]
  rw [hde,←hd,Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc] at hback
  have hq':U*(star U*Q*U)*star U=Q:=by
    calc
      _=(U*star U)*Q*(U*star U):=by noncomm_ring
      _=Q:=by rw [U2,Matrix.one_mul,Matrix.mul_one]
  rwa [hq',U2] at hback


omit [DecidableEq ι] in
theorem originalPosSemidefScalar944 {A:Matrix ι ι ℝ} (hA:A.PosSemidef)
    {a:ℝ} (ha:0≤a) : (a • A).PosSemidef := by
  constructor
  · change star (a • A)=a • A
    have h : star A=A:=hA.1
    rw [star_smul,star_trivial,h]
  · intro z
    rw [smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg ha (hA.2 z)

/-- Same covariance cap and diagonal actual endpoint tilt ensure
the needed half-precision form order without an assumed eigensystem. -/
theorem originalDiagonalHalfPrecision944 (C Q:Matrix ι ι ℝ) {K:ℝ}
    (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (t:ι→ℝ) (ht:∀ i,t i≤1/(2*K)) :
    ((1/2:ℝ) • Q-diagonal t).PosSemidef := by
  have h1:=originalPosSemidefScalar944
    (originalCovariancePrecisionFloor944 C Q hK hQ hC hcap)
      (show 0≤(1/2:ℝ) by norm_num)
  have h2:(diagonal (fun i=>1/(2*K)-t i)).PosSemidef:=
    posSemidef_diagonal_iff.mpr fun i=>sub_nonneg.mpr (ht i)
  have h:=h1.add h2
  have he:(1/2:ℝ) • (Q-K⁻¹ • (1:Matrix ι ι ℝ))+diagonal (fun i=>1/(2*K)-t i)=
      (1/2:ℝ) • Q-diagonal t:=by
    ext i j
    by_cases h:i=j
    · subst j
      simp [Matrix.one_apply]
      field_simp [hK.ne']
      ring
    · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  rwa [he] at h

#print axioms originalPosSemidefScalar944
#print axioms originalDiagonalHalfPrecision944


theorem originalActualEndpointGaussian944 {γ:Type} [Fintype γ]
    (C Q:Matrix ι ι ℝ) {K D:ℝ}
    (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (d:γ→ι→ℝ) (x:γ→ℝ)
    (hd:∀ g i,0≤d g i) (hx:∀ g,0≤x g)
    (hD:∀ g,∑ i,d g i≤D)
    (hsmall:∀ i,16*(∑ g,d g i*x g)≤1/(2*K)) :
    let T:=diagonal (fun i=>16*(∑ g,d g i*x g))
    (∫ z:ι→ℝ,Real.exp (-originalRealQuadratic944 (Q-T) z/2)) /
    (∫ z:ι→ℝ,Real.exp (-originalRealQuadratic944 Q z/2))≤
      Real.exp (16*K*D*(∑ g,x g)) := by
  dsimp only
  let t:=fun i:ι=>16*(∑ g,d g i*x g)
  have ht:∀ i,0≤t i:=fun i=>mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun g _=>mul_nonneg (hd g i) (hx g))
  have h:=originalPhysicalMarkedGaussianBound944 C Q (diagonal t) hQ hC
    (posSemidef_diagonal_iff.mpr ht) (originalDiagonalHalfPrecision944 C Q hK hQ hC hcap t hsmall)
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have ccap:∀ i,C i i≤K:=by
    intro i
    have hh:=hcap.2 (Pi.single i 1)
    simp only [←Pi.single_star,star_one,mulVec_single_one,single_dotProduct] at hh
    simp only [one_mul,Matrix.transpose_apply] at hh
    simp [Matrix.one_apply] at hh
    linarith
  have htrace:trace (C*diagonal t)=16*(∑ i,C i i*(∑ g,d g i*x g)):=by
    unfold Matrix.trace
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.mul_diagonal,t]
    ring
  rw [htrace]
  have hb:=originalEndpointTrace944 (fun i=>C i i) d x hK.le ccap hd hx hD
  nlinarith
#print axioms originalActualEndpointGaussian944

#print axioms originalCovariancePrecisionFloor944
end
end XuGap
