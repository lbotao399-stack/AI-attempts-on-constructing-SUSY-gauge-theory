import XuGap.OriginalMarkedSelectedCovariance944
import XuGap.OriginalMarkedTail944
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Exact normalized density and exponential tilt under the SAME
actual finite comparison Gaussian, including the original partition
denominator. Converts the previous Bochner ratio to Lebesgue
moment for the actual Markov/tail source, not a new independent
probability law. -/
namespace XuGap
open Matrix MeasureTheory Filter
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 2200000
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def originalGaussianPartition944 (Q:Matrix ι ι ℝ) : ℝ :=
  ∫ z:ι→ℝ,Real.exp (-originalRealQuadratic944 Q z/2)

def originalGaussianDensity944 (Q:Matrix ι ι ℝ) (z:ι→ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-originalRealQuadratic944 Q z/2))

theorem originalGaussianPartitionPositive944 (Q:Matrix ι ι ℝ) (hQ:Q.PosDef) :
    0<originalGaussianPartition944 Q := by
  obtain ⟨M,u,hM,hq,ht⟩:=originalWhitenTilt944 Q 0 hQ isHermitian_zero
  let f:=fun z:ι→ℝ=>Real.exp (-originalRealQuadratic944 Q z/2)
  have hf:StronglyMeasurable f:=by
    dsimp [f]
    have h:=originalRealQuadraticMeas944 Q
    exact (by fun_prop : Measurable (fun z=>Real.exp (-originalRealQuadratic944 Q z/2))).stronglyMeasurable
  have eq:∀ z, f (M.toLin' z)=Real.exp (∑ i,-(1/2:ℝ)*(z i)^2):=by
    intro z
    change Real.exp (-originalRealQuadratic944 Q (M.toLin' z)/2)=_
    rw [originalRealQuadraticCongr944,hq,←diagonal_one,originalRealQuadraticDiagonal944]
    congr 1
    simp only [one_mul]
    rw [←Finset.sum_neg_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have h:=originalCommonGaussianChange944 M hM f hf
  simp_rw [eq] at h
  rw [originalGaussianSeparated944 (fun _=>(1/2:ℝ))] at h
  have hl:0<∏ _i:ι,Real.sqrt (Real.pi/(1/2)):=Finset.prod_pos fun i _=>Real.sqrt_pos.2 (by positivity)
  have hr : 0 < |M.det⁻¹| := abs_pos.mpr (inv_ne_zero hM)
  change 0<∫ z,f z
  exact pos_of_mul_pos_right (h ▸ hl) hr.le

theorem originalGaussianIntegrable944 (Q:Matrix ι ι ℝ) (hQ:Q.PosDef) :
    Integrable (fun z:ι→ℝ=>Real.exp (-originalRealQuadratic944 Q z/2)) := by
  by_contra h
  have h0:=integral_undef h
  exact (originalGaussianPartitionPositive944 Q hQ).ne' h0

def originalGaussianMeasure944 (Q:Matrix ι ι ℝ) : Measure (ι→ℝ) :=
  (ENNReal.ofReal (originalGaussianPartition944 Q))⁻¹ •
    volume.withDensity (originalGaussianDensity944 Q)

theorem originalGaussianLIntegral944 (Q T:Matrix ι ι ℝ)
    (hQ:Q.PosDef) (hQT:(Q-T).PosDef) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (originalRealQuadratic944 T z/2)) ∂originalGaussianMeasure944 Q)=
      ENNReal.ofReal (originalGaussianPartition944 (Q-T)/originalGaussianPartition944 Q) := by
  have hF:Measurable (originalGaussianDensity944 Q):=by
    unfold originalGaussianDensity944
    have h:=originalRealQuadraticMeas944 Q
    fun_prop
  have hG:Measurable (fun z=>ENNReal.ofReal (Real.exp (originalRealQuadratic944 T z/2))):=by
    have h:=originalRealQuadraticMeas944 T
    fun_prop
  unfold originalGaussianMeasure944
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hF hG]
  have he:∀ z,originalGaussianDensity944 Q z*ENNReal.ofReal (Real.exp (originalRealQuadratic944 T z/2))=
      ENNReal.ofReal (Real.exp (-originalRealQuadratic944 (Q-T) z/2)):=by
    intro z
    unfold originalGaussianDensity944
    rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
    congr 2
    simp [originalRealQuadratic944,sub_mulVec,dotProduct_sub]
    ring
  simp only [Pi.mul_apply,smul_eq_mul,he]
  rw [←ofReal_integral_eq_lintegral_ofReal (originalGaussianIntegrable944 (Q-T) hQT)
    (Eventually.of_forall fun z=>Real.exp_nonneg _)]
  rw [←ENNReal.div_eq_inv_mul, ←ENNReal.ofReal_div_of_pos (originalGaussianPartitionPositive944 Q hQ)]
  rfl

theorem originalGaussianMomentBound944 (C Q T:Matrix ι ι ℝ)
    (hQ:Q.PosDef) (hC:Q*C=1)
    (hT:T.PosSemidef) (hHalf:((1/2:ℝ) • Q-T).PosSemidef) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (originalRealQuadratic944 T z/2)) ∂originalGaussianMeasure944 Q)
    ≤ ENNReal.ofReal (Real.exp (trace (C*T))) := by
  have hqt:(Q-T).PosDef:=by
    have h:= (originalPositiveCovarianceScale944 hQ (by norm_num: (0:ℝ)<1/2)).add_posSemidef hHalf
    have eq:(1/2:ℝ) • Q+((1/2:ℝ) • Q-T)=Q-T:=by
      rw [←add_sub_assoc,←add_smul]; norm_num
    exact eq ▸ h
  rw [originalGaussianLIntegral944 Q T hQ hqt]
  exact ENNReal.ofReal_le_ofReal (originalPhysicalMarkedGaussianBound944 C Q T hQ hC hT hHalf)


theorem originalGaussianProbability944 (Q:Matrix ι ι ℝ) (hQ:Q.PosDef) :
    IsProbabilityMeasure (originalGaussianMeasure944 Q) := by
  have h:=originalGaussianLIntegral944 Q 0 hQ (by simpa using hQ)
  simp [originalRealQuadratic944, (originalGaussianPartitionPositive944 Q hQ).ne'] at h
  exact ⟨h⟩

/-- The actual distinct physical representatives in the common
comparison Gaussian, not a separately fitted probability measure.
A diagonal tilt on the injective roster gives the exact exponential
tail event bound even for correlated physical coordinates. -/
theorem originalGaussianDistinctPhysicalTail944 {κ:Type} [Fintype κ] [DecidableEq κ]
    (C Q:Matrix ι ι ℝ) {K a R:ℝ} (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha:0≤a) (has:2*a≤1/(2*K)) (hR:0≤R) (e:κ↪ι) :
    (originalGaussianMeasure944 Q) {z | ∀ j:κ, R≤|z (e j)|}
      ≤ ENNReal.ofReal (Real.exp ((2*a*K-a*R^2)*(Fintype.card κ:ℝ))) := by
  classical
  let t:ι→ℝ:=fun i=>if i∈Finset.univ.map e then 2*a else 0
  let T:=diagonal t
  have ht:∀ i,0≤t i:=by intro i; dsimp [t]; split <;> linarith
  have hts:∀ i,t i≤1/(2*K):=by
    intro i
    dsimp [t]
    split
    · exact has
    · positivity
  have hm:=originalGaussianMomentBound944 C Q T hQ hC
    (posSemidef_diagonal_iff.mpr ht) (originalDiagonalHalfPrecision944 C Q hK hQ hC hcap t hts)
  have htrace:trace (C*T)≤2*a*K*(Fintype.card κ:ℝ):=by
    have ccap:∀ i,C i i≤K:=by
      intro i
      have h:=hcap.dotProduct_mulVec_nonneg (Pi.single i 1)
      simp only [←Pi.single_star,star_one,mulVec_single_one,single_dotProduct,one_mul,Matrix.transpose_apply] at h
      simp [Matrix.one_apply] at h
      linarith
    change (∑ i,(C*diagonal t) i i)≤_
    simp only [Matrix.mul_diagonal]
    calc
      _≤∑ i,K*t i:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (ccap i) (ht i)
      _=2*a*K*(Fintype.card κ:ℝ):=by
        simp only [t,mul_ite,mul_zero,Finset.sum_ite_mem,Finset.sum_const,Finset.univ_inter,Finset.card_map,Finset.card_univ,nsmul_eq_mul]
        ring
  have hform:∀ z, originalRealQuadratic944 T z/2=a*(∑ j:κ,(z (e j))^2):=by
    intro z
    rw [originalRealQuadraticDiagonal944]
    simp only [T,t,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_map]
    rw [←Finset.mul_sum]
    ring
  simp_rw [hform] at hm
  exact originalDistinctTail944 (originalGaussianMeasure944 Q) (fun j z=>z (e j))
    (fun j=>measurable_pi_apply _ ) ha hR (hm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr htrace)))

#print axioms originalGaussianProbability944
#print axioms originalGaussianDistinctPhysicalTail944

#print axioms originalGaussianPartitionPositive944
#print axioms originalGaussianIntegrable944
#print axioms originalGaussianLIntegral944
#print axioms originalGaussianMomentBound944
end
end XuGap
