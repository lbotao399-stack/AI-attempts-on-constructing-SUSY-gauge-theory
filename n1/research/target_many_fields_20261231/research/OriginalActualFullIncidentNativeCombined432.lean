import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Union
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import OriginalActualCompulsoryOwnerPhysicalData851
import OriginalActualWholeMatchingAggregate851Port
import XuGap.OriginalMarkedGaussianWhiten944
import XuGap.OriginalMixedPackingComponents944
import XuGap.OriginalSeedEnergyAllocation944
import XuGap.OriginalShortMandatoryHalo851

/-! Combined strict Lean 4.32 port of the actual original selected Gaussian/incident integration source and new native owner binding. Original module bodies in exact dependency order, explicit API edits documented by archive checksums. NOT a claim of byte-identical old 4.19 module replay. -/

/-! Exact source body port: XuGap.OriginalMarkedGaussianSpectrum944 (see manifest). -/
section
/-! Actual common covariance spectrum: C is inverse precision Q;
T is the actual PSD quadratic tilt and T≤Q/2 in form order.
The transformed eigenvalues are bounded and trace equals trace(C T).
This plus GaussianChange makes the finite real Gaussian determinant
bound exact in the original coordinates. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem originalWhitenTrace944 (C Q T M:Matrix ι ι ℝ) (u:ι→ℝ)
    (hC:Q*C=1) (hM:star M*Q*M=1) (hT:star M*T*M=diagonal u) :
    ∑ i,u i=trace (C*T) := by
  have h1:star M*(Q*M)=1:=by simpa [Matrix.mul_assoc] using hM
  have h2:(Q*M)*star M=1:=mul_eq_one_comm.mp h1
  have h3:Q*(M*star M)=1:=by simpa [Matrix.mul_assoc] using h2
  have h4:M*star M=C:= (Matrix.inv_eq_right_inv h3).symm.trans (Matrix.inv_eq_right_inv hC)
  calc
    _=trace (diagonal u):=(trace_diagonal u).symm
    _=trace (star M*T*M):=by rw [hT]
    _=trace (M*(star M*T)):=trace_mul_comm _ _
    _=trace (C*T):=by rw [←Matrix.mul_assoc,h4]

theorem originalWhitenSpectrum944 (C Q T:Matrix ι ι ℝ)
    (hQ:Q.PosDef) (hC:Q*C=1)
    (hT:T.PosSemidef) (hHalf:((1/2:ℝ) • Q-T).PosSemidef) :
    ∃ M:Matrix ι ι ℝ, ∃ u:ι→ℝ, M.det≠0 ∧ star M*Q*M=1 ∧ star M*T*M=diagonal u ∧
      (∀ i,0≤u i) ∧ (∀ i,u i≤1/2) ∧ (∑ i,u i=trace (C*T)) := by
  obtain ⟨M,u,hM,hq,ht⟩:=originalWhitenTilt944 Q T hQ hT.1
  refine ⟨M,u,hM,hq,ht,?_,?_,originalWhitenTrace944 C Q T M u hC hq ht⟩
  · have h:=hT.conjTranspose_mul_mul_same M
    change (star M*T*M).PosSemidef at h
    rw [ht] at h
    exact posSemidef_diagonal_iff.mp h
  · have h:=hHalf.conjTranspose_mul_mul_same M
    change (star M*((1/2:ℝ) • Q-T)*M).PosSemidef at h
    have e:star M*((1/2:ℝ) • Q-T)*M=(1/2:ℝ) • (star M*Q*M) - star M*T*M := by
      rw [Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,smul_mul_assoc]
    rw [e,hq,ht] at h
    have d:(1/2:ℝ) • (1:Matrix ι ι ℝ)-diagonal u=diagonal (fun i=>1/2-u i) := by
      ext i j
      by_cases h:i=j
      · subst j; simp
      · simp [h]
    rw [d] at h
    intro i
    have hh:=posSemidef_diagonal_iff.mp h i
    linarith

#print axioms originalWhitenTrace944
#print axioms originalWhitenSpectrum944
end
end XuGap
end

/-! Exact source body port: XuGap.OriginalMarkedGaussianPhysical944 (see manifest). -/
section
/-! The complete finite physical-coordinate real comparison
Gaussian determinant reduction. C,Q are actual covariance and
precision, and T is the actual PSD tilt with half-precision bound.
No fitted eigenvalues or independence of physical coordinates.
The original selected covariance/tilt bound must still be supplied. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators
set_option maxHeartbeats 2200000
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def originalRealQuadratic944 (Q:Matrix ι ι ℝ) (z:ι→ℝ) : ℝ :=
  star z ⬝ᵥ Q *ᵥ z

omit [DecidableEq ι] in
theorem originalRealQuadraticMeas944 (Q:Matrix ι ι ℝ) :
    Measurable (originalRealQuadratic944 Q) := by
  unfold originalRealQuadratic944
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial]
  fun_prop

theorem originalRealQuadraticCongr944 (Q M:Matrix ι ι ℝ) (z:ι→ℝ) :
    originalRealQuadratic944 Q (M.toLin' z)=originalRealQuadratic944 (star M*Q*M) z := by
  simp only [originalRealQuadratic944,Matrix.toLin'_apply,star_mulVec,dotProduct_mulVec,vecMul_vecMul]
  rfl

theorem originalRealQuadraticDiagonal944 (u:ι→ℝ) (z:ι→ℝ) :
    originalRealQuadratic944 (diagonal u) z=∑ i,u i*(z i)^2 := by
  unfold originalRealQuadratic944
  simp only [Matrix.mulVec_diagonal,dotProduct,Pi.star_apply,star_trivial]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem originalPhysicalMarkedGaussianBound944 (C Q T:Matrix ι ι ℝ)
    (hQ:Q.PosDef) (hC:Q*C=1)
    (hT:T.PosSemidef) (hHalf:((1/2:ℝ) • Q-T).PosSemidef) :
    (∫ z:ι→ℝ,Real.exp (-originalRealQuadratic944 (Q-T) z/2)) /
    (∫ z:ι→ℝ,Real.exp (-originalRealQuadratic944 Q z/2))
      ≤Real.exp (trace (C*T)) := by
  obtain ⟨M,u,hM,hq,ht,hu,hu1,htrace⟩:=originalWhitenSpectrum944 C Q T hQ hC hT hHalf
  have qform:∀ z, originalRealQuadratic944 Q (M.toLin' z)=∑ i,(z i)^2:=by
    intro z
    rw [originalRealQuadraticCongr944,hq,←diagonal_one,originalRealQuadraticDiagonal944]
    simp
  have rform:∀ z, originalRealQuadratic944 (Q-T) (M.toLin' z)=∑ i,(1-u i)*(z i)^2:=by
    intro z
    have d:star M*(Q-T)*M=diagonal (fun i=>1-u i):=by
      rw [Matrix.mul_sub,Matrix.sub_mul,hq,ht,←diagonal_one,←diagonal_sub]
    rw [originalRealQuadraticCongr944,d,originalRealQuadraticDiagonal944]
  exact originalPhysicalGaussianTilt944 M hM _ _
    (originalRealQuadraticMeas944 Q) (originalRealQuadraticMeas944 (Q-T))
    u qform rform hu hu1 htrace.le

#print axioms originalRealQuadraticMeas944
#print axioms originalRealQuadraticCongr944
#print axioms originalRealQuadraticDiagonal944
#print axioms originalPhysicalMarkedGaussianBound944
end
end XuGap
end

/-! Exact source body port: XuGap.OriginalMarkedCovarianceCap944 (see manifest). -/
section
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
  have U1:star U*U=1:=Unitary.coe_star_mul_self hQ.1.eigenvectorUnitary
  have U2:U*star U=1:=Unitary.coe_mul_star_self hQ.1.eigenvectorUnitary
  have hd:star U*Q*U=diagonal d:=by
    simpa [U,d,Function.comp_def,Unitary.conjStarAlgAut_star_apply] using hQ.1.conjStarAlgAut_star_eigenvectorUnitary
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
    · subst j; simp [(hp i).ne']
    · simp [h]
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
    · subst j; simp
    · simp [h]
  rw [hde,←hd,Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc] at hback
  have hq':U*(star U*Q*U)*star U=Q:=by
    calc
      _=(U*star U)*Q*(U*star U):=by noncomm_ring
      _=Q:=by rw [U2,Matrix.one_mul,Matrix.mul_one]
  rwa [hq',U2] at hback


omit [Fintype ι] [DecidableEq ι] in
theorem originalPosSemidefScalar944 {A:Matrix ι ι ℝ} (hA:A.PosSemidef)
    {a:ℝ} (ha:0≤a) : (a • A).PosSemidef := by
  exact hA.smul ha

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
      simp
      field_simp [hK.ne']
      ring
    · simp [h]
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
    have hh:=hcap.dotProduct_mulVec_nonneg (Pi.single i 1)
    simp only [←Pi.single_star,star_one,mulVec_single_one,single_dotProduct] at hh
    simp only [one_mul] at hh
    simp at hh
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
end

/-! Exact source body port: XuGap.OriginalMarkedSelectedCovariance944 (see manifest). -/
section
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

omit [Fintype ι] [Fintype κ] in
theorem originalSelectedCovarianceCap944 (C:Matrix ι ι ℝ) {K:ℝ}
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef) (e:κ↪ι) :
    (K • (1:Matrix κ κ ℝ)-C.submatrix e e).PosSemidef := by
  have h:=hcap.submatrix e
  have eq:(K • (1:Matrix ι ι ℝ)-C).submatrix e e=K • (1:Matrix κ κ ℝ)-C.submatrix e e:=by
    ext i j
    by_cases h:i=j
    · subst j; simp [Matrix.submatrix_apply]
    · simp [Matrix.submatrix_apply,h,e.injective.eq_iff]
  rwa [eq] at h

omit [Fintype κ] [DecidableEq κ] in
theorem originalPositiveCovarianceScale944 {C:Matrix κ κ ℝ} (hC:C.PosDef) {r:ℝ} (hr:0<r) :
    (r • C).PosDef := by
  exact hC.smul hr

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
end

/-! Exact source body port: XuGap.OriginalMarkedTail944 (see manifest). -/
section
/-! Spin Gaussian §3 actual distinct-coordinate tail charge.
One common real comparison Gaussian measure and its exact
exponential moment are the source. Only distinct physical
representatives indexed by ι count; repeated events must be
grouped upstream. No extra independence assumption. -/
namespace XuGap
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option maxHeartbeats 1000000

theorem originalDistinctTail944 {Ω ι:Type} [MeasurableSpace Ω] [Fintype ι]
    (μ:Measure Ω) (Z:ι→Ω→ℝ) (hZ:∀ i,Measurable (Z i))
    {a T C:ℝ} (ha:0≤a) (hT:0≤T)
    (hm:(∫⁻ w,ENNReal.ofReal (Real.exp (a*(∑ i,(Z i w)^2))) ∂μ)
      ≤ENNReal.ofReal (Real.exp (C*(Fintype.card ι:ℝ)))) :
    μ {w | ∀ i,T≤|Z i w|}
      ≤ENNReal.ofReal (Real.exp ((C-a*T^2)*(Fintype.card ι:ℝ))) := by
  classical
  let f:Ω→ℝ≥0∞ := fun w=>ENNReal.ofReal (Real.exp (a*(∑ i,(Z i w)^2)))
  let t:ℝ:=a*(T^2*(Fintype.card ι:ℝ))
  have hf:Measurable f:=by
    dsimp [f]
    fun_prop
  have hsubset:{w | ∀ i,T≤|Z i w|}⊆{w|ENNReal.ofReal (Real.exp t)≤f w}:=by
    intro w hw
    have hstep:∀ i,T^2≤(Z i w)^2 := by
      intro i
      have hh:=hw i
      rw [←sq_abs (Z i w)]
      exact pow_le_pow_left₀ hT hh 2
    have hsum: (T^2*(Fintype.card ι:ℝ))≤∑ i,(Z i w)^2:=by
      calc
        _=∑ _i:ι,T^2:=by simp [mul_comm]
        _≤_:=Finset.sum_le_sum fun i _=>hstep i
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum ha))
  refine (measure_mono hsubset).trans ?_
  have hmark:=meas_ge_le_lintegral_div (μ:=μ) hf.aemeasurable
    (ε:=ENNReal.ofReal (Real.exp t)) (by simp [Real.exp_pos]) (by simp)
  refine hmark.trans ?_
  refine (ENNReal.div_le_div_right hm _).trans_eq ?_
  rw [←ENNReal.ofReal_div_of_pos (Real.exp_pos t),←Real.exp_sub]
  congr 2
  dsimp [t]
  ring

#print axioms originalDistinctTail944
end XuGap
end

/-! Exact source body port: XuGap.OriginalMarkedGaussianProbability944 (see manifest). -/
section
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
      simp only [←Pi.single_star,star_one,mulVec_single_one,single_dotProduct,one_mul] at h
      simp at h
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
    simp only [t,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_map]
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
end

/-! Exact source body port: XuGap.OriginalSelectedGaussianVectorTail944 (see manifest). -/
section
/-! November (12.4): one physical tail index may have several real
Lie/color coordinates. Group a distinct physical index once, tilt all
its real coordinates on the actual same selected covariance. -/
namespace XuGap
open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι κ χ:Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [Fintype χ]

theorem originalSelectedGaussianVectorTail944
    (C Q:Matrix ι ι ℝ) {K a R:ℝ} (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha:0≤a) (has:2*a≤1/(2*K)) (e:κ×χ↪ι) :
    (originalGaussianMeasure944 Q) {z | ∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}
      ≤ ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))) := by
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
  have htrace:trace (C*T)≤2*a*K*(Fintype.card χ:ℝ)*(Fintype.card κ:ℝ):=by
    have ccap:∀ i,C i i≤K:=by
      intro i
      have h:=hcap.dotProduct_mulVec_nonneg (Pi.single i 1)
      simp only [←Pi.single_star,star_one,mulVec_single_one,single_dotProduct,one_mul] at h
      simp at h
      linarith
    change (∑ i,(C*diagonal t) i i)≤_
    simp only [Matrix.mul_diagonal]
    calc
      _≤∑ i,K*t i:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (ccap i) (ht i)
      _=2*a*K*(Fintype.card χ:ℝ)*(Fintype.card κ:ℝ):=by
        simp only [t,mul_ite,mul_zero,Finset.sum_ite_mem,Finset.sum_const,Finset.univ_inter,Finset.card_map,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
        ring
  have hform:∀ z, originalRealQuadratic944 T z/2=a*(∑ j:κ,∑ c:χ,(z (e (j,c)))^2):=by
    intro z
    rw [originalRealQuadraticDiagonal944]
    simp only [t,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_map]
    rw [←Finset.mul_sum,Fintype.sum_prod_type]
    ring
  simp_rw [hform] at hm
  have hTilt:=hm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr htrace))
  let f:(ι→ℝ)→ℝ≥0∞ := fun z=>ENNReal.ofReal (Real.exp (a*(∑ j:κ,∑ c:χ,(z (e (j,c)))^2)))
  let v:ℝ:=a*(R^2*(Fintype.card κ:ℝ))
  have hf:Measurable f:=by dsimp [f];fun_prop
  have hh:{z:ι→ℝ | ∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}⊆{z|ENNReal.ofReal (Real.exp v)≤f z}:=by
    intro z hz
    have hsum:R^2*(Fintype.card κ:ℝ)≤∑ j:κ,∑ c:χ,(z (e (j,c)))^2:=by
      calc
        _=∑ _j:κ,R^2:=by simp [mul_comm]
        _≤_:=Finset.sum_le_sum fun j _=>hz j
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum ha))
  refine (measure_mono hh).trans ?_
  have hmark:=meas_ge_le_lintegral_div (μ:=originalGaussianMeasure944 Q) hf.aemeasurable
    (ε:=ENNReal.ofReal (Real.exp v)) (by simp [Real.exp_pos]) (by simp)
  refine hmark.trans ?_
  refine (ENNReal.div_le_div_right hTilt _).trans_eq ?_
  rw [←ENNReal.ofReal_div_of_pos (Real.exp_pos v),←Real.exp_sub]
  congr 2
  dsimp [v]
  ring

#print axioms originalSelectedGaussianVectorTail944
end
end XuGap
end

/-! Exact source body port: XuGap.OriginalSelectedRatioFourth944 (see manifest). -/
section
/-! Actual November (10.27) on one common comparison covariance.
The selected ratio labels and endpoint multiplicities are literal:
no independence and no doubling a repeated physical endpoint.
The original pointwise envelope is supplied by (10.25) and the
actual ratio-factor estimate; their scalar integrated fourth-power
price is derived here. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι γ:Type} [Fintype ι] [DecidableEq ι] [Fintype γ]

theorem originalSelectedRatioProduct944
    (d:γ→ι→ℝ) (x:γ→ℝ) (z:ι→ℝ) (F:γ→ℝ)
    (_hx:∀ g,0≤x g) (hF:∀ g,0≤F g)
    (hf:∀ g,F g≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2))) :
    (∏ g,F g)^4 ≤
      (∏ g,x g)^4 * Real.exp (8*(∑ g,x g)) *
      Real.exp (originalRealQuadratic944
        (diagonal (fun i=>16*(∑ g,d g i*x g))) z/2) := by
  have hprod : (∏ g,F g)≤∏ g,x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)) :=
    Finset.prod_le_prod (fun g _=>hF g) (fun g _=>hf g)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun g _=>hF g) hprod 4
  refine hpow.trans_eq ?_
  rw [Finset.prod_mul_distrib,←Real.exp_sum,mul_pow,←Real.exp_nat_mul]
  rw [mul_assoc,←Real.exp_add]
  congr 2
  rw [originalRealQuadraticDiagonal944]
  have hcross : (∑ g,x g*(∑ i,d g i*(z i)^2)) =
      ∑ i,(∑ g,d g i*x g)*(z i)^2 := by
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun g _=>by ring))
  have h1 : (∑ g,2*x g*(1+∑ i,d g i*(z i)^2)) =
      2*(∑ g,x g)+2*(∑ i,(∑ g,d g i*x g)*(z i)^2) := by
    rw [←hcross,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun g _=>by ring)
  rw [h1]
  have h2 : (∑ i,16*(∑ g,d g i*x g)*(z i)^2) =
      16*(∑ i,(∑ g,d g i*x g)*(z i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  rw [h2]
  ring

theorem originalSelectedRatioFourth944
    (C Q:Matrix ι ι ℝ) {K D:ℝ}
    (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (d:γ→ι→ℝ) (x:γ→ℝ) (F:γ→(ι→ℝ)→ℝ)
    (hd:∀ g i,0≤d g i) (hx:∀ g,0≤x g)
    (hD:∀ g,∑ i,d g i≤D)
    (hsmall:∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hF:∀ g z,0≤F g z)
    (hf:∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2))) :
    (∫⁻ z, ENNReal.ofReal ((∏ g,F g z)^4) ∂originalGaussianMeasure944 Q)
      ≤ ENNReal.ofReal ((∏ g,x g)^4 * Real.exp ((8+16*K*D)*(∑ g,x g))) := by
  let t:ι→ℝ:=fun i=>16*(∑ g,d g i*x g)
  let T:=diagonal t
  let B:= (∏ g,x g)^4 * Real.exp (8*(∑ g,x g))
  have hB:0≤B:=mul_nonneg (by positivity) (Real.exp_nonneg _)
  have ht:∀ i,0≤t i:=fun i=>mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun g _=>mul_nonneg (hd g i) (hx g))
  have hm:=originalGaussianMomentBound944 C Q T hQ hC
    (posSemidef_diagonal_iff.mpr ht) (originalDiagonalHalfPrecision944 C Q hK hQ hC hcap t hsmall)
  have htrace:trace (C*T)≤16*K*D*(∑ g,x g):=by
    have ccap:∀ i,C i i≤K:=by
      intro i
      have hh:=hcap.dotProduct_mulVec_nonneg (Pi.single i 1)
      simp only [←Pi.single_star,star_one,mulVec_single_one,single_dotProduct,one_mul] at hh
      simp at hh
      linarith
    change (∑ i,(C*diagonal t) i i)≤_
    have he : (∑ i,(C*diagonal t) i i)=16*(∑ i,C i i*(∑ g,d g i*x g)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>by simp [Matrix.mul_diagonal,t]; ring)
    rw [he]
    have h:=originalEndpointTrace944 (fun i=>C i i) d x hK.le ccap hd hx hD
    nlinarith
  calc
    _≤∫⁻ z, ENNReal.ofReal B *
      ENNReal.ofReal (Real.exp (originalRealQuadratic944 T z/2)) ∂originalGaussianMeasure944 Q :=
      lintegral_mono fun z=>by
        rw [←ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal
          (originalSelectedRatioProduct944 d x z (fun g=>F g z) hx (fun g=>hF g z) (fun g=>hf g z))
    _=ENNReal.ofReal B * (∫⁻ z,ENNReal.ofReal (Real.exp (originalRealQuadratic944 T z/2)) ∂originalGaussianMeasure944 Q) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤ENNReal.ofReal B * ENNReal.ofReal (Real.exp (16*K*D*(∑ g,x g))) :=
      mul_le_mul_right (hm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr htrace))) _
    _= _ := by
      rw [←ENNReal.ofReal_mul hB]
      congr 1
      dsimp [B]
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring

#print axioms originalSelectedRatioProduct944
#print axioms originalSelectedRatioFourth944
end
end XuGap
end

/-! Exact source body port: XuGap.OriginalSelectedGaussianScoreMoment944 (see manifest). -/
section
/-! Actual selected Gaussian score bound from one global scaled tilt.
November (12.7) has a fixed-degree polynomial score on the same
held-coordinate marginal. Scaling the tilt by card+1 gives a
polynomial dimension price, not an exponential volume price or
independent Gaussian coordinates. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem originalSelectedGaussianPolynomialMoment944
    (C Q:Matrix ι ι ℝ) {K:ℝ}
    (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef) (n:ℕ) :
    (∫⁻ z,ENNReal.ofReal ((1+∑ i,(z i)^2)^n) ∂originalGaussianMeasure944 Q)
      ≤ ENNReal.ofReal ((n.factorial:ℝ)*(4*(1+K)*((Fintype.card ι:ℝ)+1))^n*Real.exp (3/4)) := by
  let a:ℝ:=4*(1+K)*((Fintype.card ι:ℝ)+1)
  let t:ℝ:=a⁻¹
  let T:=diagonal (fun _ :ι=>2*t)
  have ha:0<a:=by dsimp [a]; positivity
  have ht:0<t:=inv_pos.mpr ha
  have htQuarter:t≤1/4:=by
    have hd:0≤(Fintype.card ι:ℝ):=by positivity
    have h:4≤a:=by dsimp [a]; nlinarith [mul_nonneg hK.le hd]
    dsimp [t]
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ ha (by norm_num: (0:ℝ)<4)).2 (by linarith)
  have htHalf:2*t≤1/(2*K):=by
    have hd:0≤(Fintype.card ι:ℝ):=by positivity
    have h:4*K≤a:=by dsimp [a]; nlinarith [mul_nonneg hK.le hd]
    dsimp [t]
    rw [←div_eq_mul_inv]
    apply (div_le_div_iff₀ ha (by positivity:0<2*K)).2
    linarith
  have hm:=originalGaussianMomentBound944 C Q T hQ hC
    (posSemidef_diagonal_iff.mpr fun _=>by positivity)
    (originalDiagonalHalfPrecision944 C Q hK hQ hC hcap (fun _=>2*t) (fun _=>htHalf))
  have hc:∀ i,C i i≤K:=by
    intro i
    have hh:=hcap.dotProduct_mulVec_nonneg (Pi.single i 1)
    simp only [←Pi.single_star,star_one,mulVec_single_one,single_dotProduct,
      one_mul] at hh
    simp at hh
    linarith
  have htrace:trace (C*T)≤1/2:=by
    change (∑ i,(C*diagonal (fun _ :ι=>2*t)) i i)≤_
    simp only [Matrix.mul_diagonal]
    calc
      _≤∑ _i:ι,K*(2*t):=Finset.sum_le_sum fun i _=>
        mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _=(Fintype.card ι:ℝ)*K*(2*t):=by simp [Finset.sum_const]; ring
      _≤1/2:=by
        have hd:0≤(Fintype.card ι:ℝ):=by positivity
        have h:4*K*(Fintype.card ι:ℝ)≤a:=by
          dsimp [a]
          nlinarith [mul_nonneg hK.le hd]
        dsimp [t]
        rw [show (Fintype.card ι:ℝ)*K*(2*a⁻¹)=
          (2*(Fintype.card ι:ℝ)*K)/a by ring]
        apply (div_le_iff₀ ha).2
        linarith
  have hform:∀ z,originalRealQuadratic944 T z/2=t*(∑ i,(z i)^2):=by
    intro z
    rw [originalRealQuadraticDiagonal944]
    rw [←Finset.mul_sum]
    ring
  simp_rw [hform] at hm
  have hTilt := hm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr htrace))
  let B:ℝ:=(n.factorial:ℝ)*a^n*Real.exp t
  have hB:0≤B:=by dsimp [B]; positivity
  have hbound(z:ι→ℝ):(1+∑ i,(z i)^2)^n≤ B*Real.exp (t*(∑ i,(z i)^2)):=by
    let s:ℝ:=1+∑ i,(z i)^2
    have hs:0≤s:=by dsimp [s]; positivity
    have h:=Real.pow_div_factorial_le_exp (t*s) (mul_nonneg ht.le hs) n
    have hp:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
    have aa:0<a^n:=pow_pos ha _
    have he:(t*s)^n / (n.factorial:ℝ)=s^n/((n.factorial:ℝ)*a^n):=by
      rw [mul_pow,show t^n=(a^n)⁻¹ by simp [t,inv_pow]]
      field_simp [ha.ne',hp.ne']
    rw [he] at h
    have hh := (div_le_iff₀ (mul_pos hp aa)).1 h
    change s^n≤_
    refine hh.trans_eq ?_
    calc
      _=((n.factorial:ℝ)*a^n)*Real.exp (t*s):=by ring
      _=((n.factorial:ℝ)*a^n)*(Real.exp t*Real.exp (t*(∑ i,(z i)^2))):=by
        dsimp [s]; rw [mul_add,mul_one,Real.exp_add]
      _=B*Real.exp (t*(∑ i,(z i)^2)):=by dsimp [B]; ring
  calc
    _≤∫⁻ z, ENNReal.ofReal B *
       ENNReal.ofReal (Real.exp (t*(∑ i,(z i)^2))) ∂originalGaussianMeasure944 Q :=
      lintegral_mono fun z=>by
        rw [←ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal (hbound z)
    _=ENNReal.ofReal B * (∫⁻ z,ENNReal.ofReal (Real.exp (t*(∑ i,(z i)^2))) ∂originalGaussianMeasure944 Q) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤ENNReal.ofReal B * ENNReal.ofReal (Real.exp (1/2)) :=mul_le_mul_right hTilt _
    _≤_ := by
      rw [←ENNReal.ofReal_mul hB]
      apply ENNReal.ofReal_le_ofReal
      dsimp [B]
      rw [mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem originalSelectedGaussianScoreLTwo944
    (C Q:Matrix ι ι ℝ) {K B:ℝ}
    (hK:0<K) (_hB:0≤B) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef) (k:ℕ)
    (score:(ι→ℝ)→ℝ)
    (hscore:∀ z,0≤score z ∧ score z≤B*(1+∑ i,(z i)^2)^k) :
    (∫⁻ z,ENNReal.ofReal ((score z)^2) ∂originalGaussianMeasure944 Q)
      ≤ ENNReal.ofReal (B^2*((2*k).factorial:ℝ)*
           (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)) := by
  have hm:=originalSelectedGaussianPolynomialMoment944 C Q hK hQ hC hcap (2*k)
  calc
    _≤∫⁻ z,ENNReal.ofReal (B^2)*
        ENNReal.ofReal ((1+∑ i,(z i)^2)^(2*k)) ∂originalGaussianMeasure944 Q :=
      lintegral_mono fun z=>by
        rw [←ENNReal.ofReal_mul (sq_nonneg B)]
        apply ENNReal.ofReal_le_ofReal
        have h:=pow_le_pow_left₀ (hscore z).1 (hscore z).2 2
        rw [mul_pow,←pow_mul] at h
        simpa [Nat.mul_comm] using h
    _=ENNReal.ofReal (B^2) * (∫⁻ z,ENNReal.ofReal ((1+∑ i,(z i)^2)^(2*k)) ∂originalGaussianMeasure944 Q) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤ENNReal.ofReal (B^2) * ENNReal.ofReal (((2*k).factorial:ℝ)*(4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)) :=
      mul_le_mul_right hm _
    _=_ :=by rw [←ENNReal.ofReal_mul (sq_nonneg B)]; congr 1; ring

#print axioms originalSelectedGaussianPolynomialMoment944
#print axioms originalSelectedGaussianScoreLTwo944
end
end XuGap
end

/-! Exact source body port: XuGap.OriginalSelectedGaussianHolder944 (see manifest). -/
section
/-! Actual November (12.5): the ratio, rare event and kernel score
are read against the one conditional selected Gaussian. This is
not a product of independent event and ratio expectations. -/
namespace XuGap
open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {Ω:Type} [MeasurableSpace Ω]
theorem originalJointComponentHolder944
    (μ:Measure Ω) (E:Set Ω) (hE:MeasurableSet E)
    (r d:Ω→ℝ≥0∞) (hr:Measurable r) (hd:Measurable d) :
    (∫⁻ z,r z*d z*(E.indicator (fun _=>1) z) ∂μ) ≤
      (∫⁻ z,(r z)^4 ∂μ)^(1/4:ℝ)*(μ E)^(1/4:ℝ)*(∫⁻ z,(d z)^2 ∂μ)^(1/2:ℝ) := by
  let I:Ω→ℝ≥0∞ := E.indicator (fun _=>1)
  have hI:Measurable I:=measurable_const.indicator hE
  have hI2:∀ z,I z^2=I z:=by
    intro z
    by_cases h:z∈E <;> simp [I,h]
  have hm:Measurable (fun z=>r z^2):=by fun_prop
  have h1:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hm.aemeasurable hI.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_two,←pow_mul] at h1
  norm_num at h1
  simp_rw [hI2] at h1
  have hIe:(∫⁻ z,I z ∂μ)=μ E:=lintegral_indicator_one hE
  rw [hIe] at h1
  have h2p:Measurable (fun z=>r z*I z):=hr.mul hI
  have h2:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two h2p.aemeasurable hd.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_two,mul_pow] at h2
  simp_rw [hI2] at h2
  have hR:=ENNReal.rpow_le_rpow h1 (show 0≤(1/2:ℝ) by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,←ENNReal.rpow_mul] at hR
  norm_num at hR h2
  calc
    _=∫⁻ z,(r z*I z)*d z ∂μ:=lintegral_congr fun z=>by dsimp [I]; ac_rfl
    _≤(∫⁻ z,r z^2*I z ∂μ)^(1/2:ℝ)*(∫⁻ z,d z^2 ∂μ)^(1/2:ℝ):=h2
    _≤_:=mul_le_mul_left hR _

#print axioms originalJointComponentHolder944
end
end XuGap
end

/-! Exact source body port: XuGap.OriginalSelectedGaussianComponent944 (see manifest). -/
section
/-! The original complete selected component (12.5), with all three
prices derived on its one conditional real Gaussian, and the bounded
factor counted once. Actual local factor envelopes, score derivatives,
physical grouped rare-event roster, and covariance are fixed inputs.
No independent event/ratio law, or signed-source positivity. -/
namespace XuGap
open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι γ κ χ:Type} [Fintype ι] [DecidableEq ι] [Fintype γ]
  [Fintype κ] [Fintype χ]

theorem originalSelectedGaussianComponent944
    (C Q:Matrix ι ι ℝ) {K D a R B S:ℝ}
    (hK:0<K) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha:0≤a) (has:2*a≤1/(2*K)) (e:κ×χ↪ι)
    (d:γ→ι→ℝ) (x:γ→ℝ) (F:γ→(ι→ℝ)→ℝ)
    (hd:∀ g i,0≤d g i) (hx:∀ g,0≤x g)
    (hD:∀ g,∑ i,d g i≤D)
    (hsmall:∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hF:∀ g z,0≤F g z) (hmF:∀ g,Measurable (F g))
    (hf:∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k:ℕ) (score bounded:(ι→ℝ)→ℝ) (hS:0≤S) (hmS:Measurable score)
    (hscore:∀ z,0≤score z ∧ score z≤S*(1+∑ i,(z i)^2)^k)
    (_hB:0≤B) (hbounded:∀ z,0≤bounded z ∧ bounded z≤B):
    (∫⁻ z, ENNReal.ofReal (bounded z*(∏ g,F g z)*score z)*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z)
        ∂originalGaussianMeasure944 Q) ≤
      ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ) := by
  classical
  let μ:=originalGaussianMeasure944 Q
  let E:Set (ι→ℝ):={z|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}
  let r:(ι→ℝ)→ℝ≥0∞:=fun z=>ENNReal.ofReal (∏ g,F g z)
  let s:(ι→ℝ)→ℝ≥0∞:=fun z=>ENNReal.ofReal (score z)
  have hE:MeasurableSet E:=by
    have he:E=⋂ j:κ,{z:ι→ℝ|R^2≤∑ c:χ,(z (e (j,c)))^2}:=by ext z; simp [E]
    rw [he]
    exact MeasurableSet.iInter fun j=>measurableSet_le measurable_const (by fun_prop)
  have hr:Measurable r:=by
    unfold r
    exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ (fun g _=>hmF g))
  have hs:Measurable s:=ENNReal.measurable_ofReal.comp hmS
  have hR0:∀ z,0≤∏ g,F g z:=fun z=>Finset.prod_nonneg fun g _=>hF g z
  have hRat:=originalSelectedRatioFourth944 C Q hK hQ hC hcap d x F hd hx hD hsmall hF hf
  have hTail:=originalSelectedGaussianVectorTail944 (R:=R) C Q hK hQ hC hcap ha has e
  have hScore:=originalSelectedGaussianScoreLTwo944 C Q hK hS hQ hC hcap k score hscore
  have hh:=originalJointComponentHolder944 μ E hE r s hr hs
  have heR:∀ z,(r z)^4=ENNReal.ofReal ((∏ g,F g z)^4):=fun z=>(ENNReal.ofReal_pow (hR0 z) 4).symm
  have heS:∀ z,(s z)^2=ENNReal.ofReal ((score z)^2):=fun z=>(ENNReal.ofReal_pow (hscore z).1 2).symm
  simp_rw [heR,heS] at hh
  have hP:=mul_le_mul' (mul_le_mul'
    (ENNReal.rpow_le_rpow hRat (show 0≤(1/4:ℝ) by norm_num))
    (ENNReal.rpow_le_rpow hTail (show 0≤(1/4:ℝ) by norm_num)))
    (ENNReal.rpow_le_rpow hScore (show 0≤(1/2:ℝ) by norm_num))
  have hPrice:=hh.trans hP
  calc
    _≤∫⁻ z,ENNReal.ofReal B*(r z*s z*E.indicator (fun _=>1) z) ∂μ:=by
      apply lintegral_mono
      intro z
      dsimp [r,s,E]
      rw [ENNReal.ofReal_mul (mul_nonneg (hbounded z).1 (hR0 z)),ENNReal.ofReal_mul (hbounded z).1]
      calc
        _=ENNReal.ofReal (bounded z)*(ENNReal.ofReal (∏ g,F g z)*ENNReal.ofReal (score z)*
             ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z)):=by ac_rfl
        _≤_:=mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbounded z).2) _
    _=ENNReal.ofReal B*(∫⁻ z,r z*s z*E.indicator (fun _=>1) z ∂μ):=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤_:=by
      simpa only [mul_assoc] using mul_le_mul_right hPrice (ENNReal.ofReal B)

#print axioms originalSelectedGaussianComponent944
end
end XuGap
end

/-! Exact original Sprint19FiniteColumns first Windows section, source slice only. Its later independent entropy/control estimates are not imported into the actual joined covariance theorem. -/
section

/-!
# November (10.18)-(10.19) on the active union

Each column has its own genuine principal compression. A row contributing
to its Gram matrix is summed over the full row set even if the row also
touches a link outside the window. Each index counts one real component.
-/

noncomputable section
namespace XuGap.Sprint19
open Matrix Finset
open scoped Matrix

variable {I G R : Type*}

structure Windows (I G : Type*) where
  loc : I ↪ G
  active : Finset G
  patch : I → Finset G
  center : ∀ i, loc i ∈ patch i
  live : ∀ i, loc i ∈ active

/-- Channel weights have already been applied to both parts of each affine row. -/
structure Rows (G R : Type*) where
  L : R → G → ℝ
  f : R → ℝ

variable [DecidableEq G]

namespace Windows
variable (w : Windows I G)

def origin (i : I) : w.patch i := ⟨w.loc i, w.center i⟩

def coeff (A : Rows G R) (r : R) (x : G) : ℝ :=
  if x ∈ w.active then A.L r x else 0

variable [Fintype R]

def gram (A : Rows G R) (i : I) : Matrix (w.patch i) (w.patch i) ℝ :=
  Matrix.of fun x y => (∑ r, w.coeff A r x * w.coeff A r y) +
    if (x : G) ∉ w.active ∧ x = y then 1 else 0

def source (A : Rows G R) (i : I) (x : w.patch i) : ℝ :=
  ∑ r, w.coeff A r x * A.f r

def col (A : Rows G R) (i : I) (x : w.patch i) : ℝ :=
  (w.gram A i)⁻¹ x (w.origin i)

def entry (A : Rows G R) (i : I) (x : G) : ℝ :=
  if hx : x ∈ w.patch i then w.col A i ⟨x, hx⟩ else 0

def cov (A : Rows G R) : Matrix I I ℝ :=
  Matrix.of fun i j => (w.entry A i (w.loc j) + w.entry A j (w.loc i)) / 2

def mean (A : Rows G R) (i : I) : ℝ :=
  - ∑ x : w.patch i, w.col A i x * w.source A i x

theorem cov_symm (A : Rows G R) : (w.cov A)ᵀ = w.cov A := by
  ext i j
  simp only [cov, transpose_apply, Matrix.of_apply, add_comm]

/-- Local data after one common lift and one common choice of active projections.
Offsets of rows vanishing on the whole active window do not need to agree. -/
structure Agree (A P : Rows G R) : Prop where
  linear : ∀ i r (x : w.patch i), w.coeff A r x = w.coeff P r x
  offset : ∀ i r (x : w.patch i), w.coeff A r x ≠ 0 → A.f r = P.f r

variable {w} {A P : Rows G R}

theorem Agree.gram_eq (h : w.Agree A P) (i : I) : w.gram A i = w.gram P i := by
  ext x y
  simp only [gram, Matrix.of_apply, h.linear i]

theorem Agree.source_eq (h : w.Agree A P) (i : I) : w.source A i = w.source P i := by
  funext x
  apply Finset.sum_congr rfl
  intro r _
  rw [← h.linear i r x]
  by_cases e : w.coeff A r x = 0
  · rw [e, zero_mul, zero_mul]
  · rw [h.offset i r x e]

theorem Agree.col_eq (h : w.Agree A P) (i : I) : w.col A i = w.col P i := by
  unfold col
  rw [h.gram_eq i]

theorem Agree.params (h : w.Agree A P) : w.cov A = w.cov P ∧ w.mean A = w.mean P := by
  constructor
  · ext i j
    simp only [cov, Matrix.of_apply, entry, h.col_eq]
  · funext i
    simp only [mean, h.col_eq, h.source_eq]

end Windows

end XuGap.Sprint19
end
#print axioms XuGap.Sprint19.Windows.Agree.gram_eq
#print axioms XuGap.Sprint19.Windows.Agree.source_eq
#print axioms XuGap.Sprint19.Windows.Agree.col_eq
#print axioms XuGap.Sprint19.Windows.Agree.params

end
/-! Exact source body port: XuGap.OriginalActualJoinedCovariance944 (see manifest). -/
section
/-! Original Integrand §3 zero cross-covariance on a complete joined
component roster, using literally the original symmetrized principal
inverse columns. The supplying component support must already contain
each actual window and its actual query geometry; no selected assignment
or positivity of the covariance is asserted here. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open XuGap.Sprint19
variable {I G R C : Type*} [DecidableEq G] [Fintype R]

structure OriginalJoinedWindowSupport944 (w:Windows I G) (C:Type*) where
  component : I → C
  support : C → Finset G
  window : ∀ i,w.patch i ⊆ support (component i)
  separated : ∀ c d,c≠d→Disjoint (support c) (support d)

theorem originalActualJoinedEntryZero944 (w:Windows I G)
    (J:OriginalJoinedWindowSupport944 w C) (A:Rows G R) (i j:I)
    (h:J.component i≠J.component j):
    w.entry A i (w.loc j)=0:=by
  have hj:w.loc j∈J.support (J.component j):=J.window j (w.center j)
  have hnot:w.loc j∉w.patch i:=by
    intro hi
    exact (Finset.disjoint_left.mp (J.separated _ _ h)) (J.window i hi) hj
  simp [Windows.entry,hnot]

theorem originalActualJoinedCovarianceZero944 (w:Windows I G)
    (J:OriginalJoinedWindowSupport944 w C) (A:Rows G R) (i j:I)
    (h:J.component i≠J.component j):
    w.cov A i j=0:=by
  simp [Windows.cov,originalActualJoinedEntryZero944 w J A i j h,
    originalActualJoinedEntryZero944 w J A j i h.symm]

variable {I₁ I₂:Type*}

/-- The two component blocks are the original restriction of the SAME
joint covariance, not new independently chosen inverses. -/
theorem originalActualJoinedCovarianceBlocks944
    (w:Windows (I₁⊕I₂) G) (J:OriginalJoinedWindowSupport944 w C) (A:Rows G R)
    (h:∀ i:I₁,∀ j:I₂,J.component (Sum.inl i)≠J.component (Sum.inr j)):
    w.cov A=Matrix.fromBlocks
      (fun i j:I₁=>w.cov A (Sum.inl i) (Sum.inl j))
      (0:Matrix I₁ I₂ ℝ) (0:Matrix I₂ I₁ ℝ)
      (fun i j:I₂=>w.cov A (Sum.inr i) (Sum.inr j)):=by
  ext i j
  cases i <;> cases j
  · rfl
  · simp [originalActualJoinedCovarianceZero944 w J A _ _ (h _ _)]
  · simp [originalActualJoinedCovarianceZero944 w J A _ _ (h _ _).symm]
  · rfl

#print axioms originalActualJoinedEntryZero944
#print axioms originalActualJoinedCovarianceZero944
#print axioms originalActualJoinedCovarianceBlocks944
end XuGap.MagneticGrid
end

/-! Exact source body port: XuGap.OriginalMarkedJoinedRegistration944 (see manifest). -/
section
/-! Actual (11.9) complete joined-support roster specialized to marked
labels and the literal #1589 selected column windows. All hard tests,
comparison paths and reference-tag queries belong to the supplied
physical support. External fixed V flag read only is excluded, as
in original Lemma 11.1. This does not prove the coefficient envelope. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open XuGap.Sprint19
variable {I G R V C Label:Type} [DecidableEq G]

/-- One physical factor's full arguments. A marked scalar retains
its parent sites even after erasure of all field arguments. -/
structure OriginalJoinedFactor944 (G Label:Type*) where
  numerical : Finset G
  paths : Finset G
  hardQueries : Finset G
  tagQueries : Finset G
  scalarParents : Finset G
  labels : Finset Label

def OriginalJoinedFactor944.complete (a:OriginalJoinedFactor944 G Label):Finset G :=
  a.numerical∪a.paths∪a.hardQueries∪a.tagQueries∪a.scalarParents

variable [Fintype V] [DecidableEq C]

def originalJoinedBlockSupport944 (s:V→Finset G) (p:V→C) (c:C):Finset G :=
  (Finset.univ.filter (fun v=>p v=c)).biUnion s

theorem originalJoinedBlockSupportRead944 (s:V→Finset G) (p:V→C) (c:C) (x:G):
    x∈originalJoinedBlockSupport944 s p c ↔ x∈mixedPackingBlock944 s p c:=by
  simp [originalJoinedBlockSupport944,mixedPackingBlock944]

theorem originalJoinedBlockSite944 (s:V→Finset G) (p:V→C) (v:V):
    s v⊆originalJoinedBlockSupport944 s p (p v):=by
  intro x hx
  apply (originalJoinedBlockSupportRead944 s p _ _).mpr
  exact ⟨v,rfl,hx⟩

theorem originalJoinedBlockDisjoint944 (s:V→Finset G) (p:V→C)
    (hp:∀ v w,p v=p w ↔ (mixedPackingGraph944 s).Reachable v w):
    ∀ c d,c≠d→Disjoint (originalJoinedBlockSupport944 s p c) (originalJoinedBlockSupport944 s p d):=by
  intro c d h
  have H:=mixedActualComponentsDisjoint944 s p hp h
  rw [Finset.disjoint_left]
  intro x hx hy
  exact (Set.disjoint_left.mp H) ((originalJoinedBlockSupportRead944 s p c x).mp hx)
    ((originalJoinedBlockSupportRead944 s p d x).mp hy)

/-- Same original selected windows belong to a unique complete
component containing the physical factor that reads them. -/
def originalJoinedMarkedWindow944 (w:Windows I G)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:I→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical):
    OriginalJoinedWindowSupport944 w C where
  component i:=p (owner i)
  support:=originalJoinedBlockSupport944 (fun v=>(a v).complete) p
  window i:=by
    intro x hx
    apply (originalJoinedBlockSupportRead944 (fun v=>(a v).complete) p (p (owner i)) x).mpr
    exact ⟨owner i,rfl,by simp [OriginalJoinedFactor944.complete,hW i hx]⟩
  separated:=originalJoinedBlockDisjoint944 _ p hp

variable [Fintype R]

theorem originalJoinedMarkedCovariance944 (w:Windows I G) (A:Rows G R)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:I→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical)
    (i j:I) (h:p (owner i)≠p (owner j)):
    w.cov A i j=0:=by
  exact originalActualJoinedCovarianceZero944 w
    (originalJoinedMarkedWindow944 w a p hp owner hW) A i j h

/-- A parent site of either label of the joined component survives
in its support before scalar extraction, independently of other
ordinary and auxiliary labels. -/

theorem originalJoinedMarkedParent944
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (parent:Label→G)
    (hPar:∀ v l,l∈(a v).labels→parent l∈(a v).scalarParents)
    (c:C) (v:V) (l:Label) (hv:p v=c) (hl:l∈(a v).labels):
    parent l∈originalJoinedBlockSupport944 (fun v=>(a v).complete) p c:=by
  apply (originalJoinedBlockSupportRead944 _ p _ _).mpr
  exact ⟨v,hv,by simp [OriginalJoinedFactor944.complete,hPar v l hl]⟩

omit [Fintype V] [DecidableEq C] in
/-- Every selected decision-influencer meets the component complete
support at a retained query; hence no outside factor may alter
that decision during assembly. -/

theorem originalJoinedMarkedQueryOwner944
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (v u:V) (x:G) (hv:x∈(a v).hardQueries) (hu:x∈(a u).complete):
    p v=p u:=by
  by_cases he:v=u
  · simp [he]
  apply (hp v u).mpr
  have H:(mixedPackingGraph944 (fun v=>(a v).complete)).Adj v u:=by
    refine ⟨he,?_⟩
    intro hd
    exact (Finset.disjoint_left.mp hd) (show x∈(a v).complete from by
      simp [OriginalJoinedFactor944.complete,hv]) hu
  exact H.reachable

#print axioms originalJoinedBlockSupportRead944
#print axioms originalJoinedBlockSite944
#print axioms originalJoinedBlockDisjoint944
#print axioms originalJoinedMarkedCovariance944
#print axioms originalJoinedMarkedParent944
#print axioms originalJoinedMarkedQueryOwner944
end XuGap.MagneticGrid
end

/-! Exact source body port: XuGap.OriginalMarkedComplexGaussian944 (see manifest). -/
section
/-! Original Spin Gaussian §2 Eq(3): on the SAME selected real
coordinates and positive precision Q, the absolute normalized
complex Gaussian density differs from its real comparison only
by (norm β / Re β)^{d/2}. No per-bond artificial factor.
This is the finite complex Gaussian integral, not the original
physical covariance transport or marginal source theorem. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def originalComplexPartition944 (Q:Matrix ι ι ℝ) (b:ℂ) : ℂ :=
  ∫ z:ι→ℝ,Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2)

theorem originalCommonComplexChange944 (M:Matrix ι ι ℝ) (hM:M.det≠0)
    (f:(ι→ℝ)→ℂ) (hf:StronglyMeasurable f) :
    (∫ z:ι→ℝ,f (M.toLin' z))=|M.det⁻¹| • (∫ z:ι→ℝ,f z) := by
  have hm:Measurable M.toLin':=M.toLin'.continuous_of_finiteDimensional.measurable
  rw [←integral_map_of_stronglyMeasurable hm hf,Real.map_matrix_volume_pi_eq_smul_volume_pi hM,
    integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _)]

omit [DecidableEq ι] in
theorem originalComplexDiagonal944 (b:ℂ) (hb:0<b.re) :
    (∫ z:ι→ℝ,Complex.exp (∑ i,-(b/2)*(z i:ℂ)^2)) =
      ∏ _i:ι,((Real.pi:ℂ)/(b/2))^(1/2:ℂ) := by
  simp_rw [Complex.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _=>ℝ) (fun _ z=>Complex.exp (-(b/2)*(z:ℂ)^2))]
  refine Finset.prod_congr rfl fun i _=>integral_gaussian_complex ?_
  simpa [Complex.div_ofNat_re] using (show 0<b.re/2 by positivity)

omit [DecidableEq ι] in
theorem originalComplexDiagonalNorm944 (b:ℂ) (hb:0<b.re) :
    ‖∫ z:ι→ℝ,Complex.exp (∑ i,-(b/2)*(z i:ℂ)^2)‖ =
      (Real.sqrt (Real.pi/(‖b‖/2)))^(Fintype.card ι) := by
  rw [originalComplexDiagonal944 b hb,norm_prod,Finset.prod_const,Finset.card_univ]
  congr 1
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.norm_cpow_real,norm_div,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,show ‖(2:ℂ)‖=2 by norm_num,Real.sqrt_eq_rpow]

theorem originalComplexPartitionCompare944 (Q:Matrix ι ι ℝ) (hQ:Q.PosDef) (b:ℂ) (hb:0<b.re) :
    0<‖originalComplexPartition944 Q b‖ ∧
    (originalGaussianPartition944 (b.re • Q))/‖originalComplexPartition944 Q b‖ =
      (‖b‖/b.re)^((Fintype.card ι:ℝ)/2) := by
  obtain ⟨M,u,hM,hq,_⟩:=originalWhitenTilt944 Q 0 hQ isHermitian_zero
  have qform:∀ z, originalRealQuadratic944 Q (M.toLin' z)=∑ i,(z i)^2:=by
    intro z
    rw [originalRealQuadraticCongr944,hq,←diagonal_one,originalRealQuadraticDiagonal944]
    simp
  let f:=fun z:ι→ℝ=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2)
  let g:=fun z:ι→ℝ=>Real.exp (-originalRealQuadratic944 (b.re • Q) z/2)
  have hqmeas:=originalRealQuadraticMeas944 Q
  have hgmeas:=originalRealQuadraticMeas944 (b.re • Q)
  have hf:StronglyMeasurable f:=by dsimp [f]; exact (by fun_prop:Measurable (fun z=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2))).stronglyMeasurable
  have hg:StronglyMeasurable g:=by dsimp [g]; exact (by fun_prop:Measurable (fun z=>Real.exp (-originalRealQuadratic944 (b.re • Q) z/2))).stronglyMeasurable
  have fform:∀ z,f (M.toLin' z)=Complex.exp (∑ i,-(b/2)*(z i:ℂ)^2):=by
    intro z
    change Complex.exp (-b*(originalRealQuadratic944 Q (M.toLin' z):ℂ)/2)=_
    rw [qform]
    push_cast
    congr 1
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have gform:∀ z,g (M.toLin' z)=Real.exp (∑ i,-(b.re/2)*(z i)^2):=by
    intro z
    change Real.exp (-originalRealQuadratic944 (b.re • Q) (M.toLin' z)/2)=_
    have e:originalRealQuadratic944 (b.re • Q) (M.toLin' z)=b.re*originalRealQuadratic944 Q (M.toLin' z):=by
      simp only [originalRealQuadratic944,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    rw [e,qform]
    congr 1
    rw [←neg_mul,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have hfint:=originalCommonComplexChange944 M hM f hf
  simp_rw [fform] at hfint
  have hfn:=congrArg norm hfint
  rw [originalComplexDiagonalNorm944 b hb,norm_smul,Real.norm_eq_abs,abs_abs] at hfn
  have hgint:=originalCommonGaussianChange944 M hM g hg
  simp_rw [gform] at hgint
  rw [originalGaussianSeparated944 (fun _=>b.re/2),Finset.prod_const,Finset.card_univ] at hgint
  have hn:0<‖b‖:=norm_pos_iff.mpr fun h=>by simp [h] at hb
  have hp:0<Real.sqrt (Real.pi/(‖b‖/2)):=Real.sqrt_pos.2 (by positivity)
  have hfnpos:0<‖∫ z,f z‖:=pos_of_mul_pos_right (hfn ▸ pow_pos hp _) (abs_nonneg _)
  refine ⟨hfnpos,?_⟩
  change (∫ z,g z)/‖∫ z,f z‖=_
  have hc:|M.det⁻¹|≠0:=abs_ne_zero.mpr (inv_ne_zero hM)
  rw [←mul_div_mul_left _ _ hc,←hgint,←hfn,←div_pow]
  have e:Real.pi/(b.re/2)/(Real.pi/(‖b‖/2))=‖b‖/b.re:=by
    field_simp [hb.ne',hn.ne',Real.pi_pos.ne']
  have es:Real.sqrt (Real.pi/(b.re/2))/Real.sqrt (Real.pi/(‖b‖/2))=Real.sqrt (‖b‖/b.re):=by
    rw [←Real.sqrt_div (by positivity : 0≤Real.pi/(b.re/2)),e]
  rw [es,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring


/-- Eq(3) pointwise absolute density on the same real coordinates. -/
theorem originalComplexDensityMagnitude944 (Q:Matrix ι ι ℝ) (hQ:Q.PosDef) (b:ℂ) (hb:0<b.re)
    (z:ι→ℝ) :
    ‖Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2) / originalComplexPartition944 Q b‖ =
      (‖b‖/b.re)^((Fintype.card ι:ℝ)/2) *
      (Real.exp (-originalRealQuadratic944 (b.re • Q) z/2)/originalGaussianPartition944 (b.re • Q)) := by
  obtain ⟨hC,hR⟩:=originalComplexPartitionCompare944 Q hQ b hb
  have hG:=originalGaussianPartitionPositive944 (b.re • Q) (originalPositiveCovarianceScale944 hQ hb)
  rw [←hR,norm_div,Complex.norm_exp]
  have hq:originalRealQuadratic944 (b.re • Q) z=b.re*originalRealQuadratic944 Q z:=by
    simp [originalRealQuadratic944,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [hq]
  have e:(-b*(originalRealQuadratic944 Q z:ℂ)/2).re=- (b.re*originalRealQuadratic944 Q z)/2:=by
    simp [Complex.div_ofNat_re,Complex.mul_re]
  rw [e]
  field_simp [hG.ne',hC.ne']


/-- The actual admissible complex strip incurs only the explicitly
stated volume-coordinate factor; no modulus per bond is added. -/
theorem originalComplexCoverFactor944 (b:ℂ) (hb:0<b.re) {D t:ℝ} (hD:0≤D)
    (hstrip:|b.im|/b.re ≤ 6/t^30) :
    (‖b‖/b.re)^(D/2) ≤ Real.exp (9*D/t^60) := by
  have hn:0<‖b‖:=norm_pos_iff.mpr fun h=>by simp [h] at hb
  have hx:0≤(b.im/b.re)^2:=sq_nonneg _
  have hab:(b.im/b.re)^2 ≤ (6/t^30)^2:=by
    have h:|b.im/b.re|≤6/t^30:=by simpa [abs_div,abs_of_pos hb] using hstrip
    rw [←sq_abs (b.im/b.re)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have e:(‖b‖/b.re)^2 = 1+(b.im/b.re)^2:=by
    rw [div_pow,Complex.sq_norm,Complex.normSq_apply]
    field_simp [hb.ne']

  have hl:0<‖b‖/b.re:=div_pos hn hb
  have hlog:Real.log (‖b‖/b.re) ≤ (b.im/b.re)^2/2 := by
    have h:=Real.log_le_sub_one_of_pos (show 0<1+(b.im/b.re)^2 by positivity)
    rw [←e,Real.log_pow] at h
    norm_num at h
    linarith
  rw [Real.rpow_def_of_pos hl]
  apply Real.exp_le_exp.mpr
  have h1:=mul_le_mul_of_nonneg_right hlog (show 0≤D/2 by positivity)
  have h2:=mul_le_mul_of_nonneg_right hab (show 0≤D/4 by positivity)
  have e2:(6/t^30)^2=36/t^60 :=by rw [div_pow,←pow_mul]; norm_num
  rw [e2] at h2
  calc
    _≤(b.im/b.re)^2/2*(D/2):=h1
    _=(b.im/b.re)^2*(D/4):=by ring
    _≤(36/t^60)*(D/4):=h2
    _=9*D/t^60:=by ring
#print axioms originalComplexDensityMagnitude944
#print axioms originalComplexCoverFactor944

#print axioms originalCommonComplexChange944
#print axioms originalComplexDiagonal944
#print axioms originalComplexDiagonalNorm944
#print axioms originalComplexPartitionCompare944
end
end XuGap
end

/-! Exact source body port: XuGap.OriginalMarkedGaussianMarginalMatrix944 (see manifest). -/
section
/-! Original actual selected Gaussian covariance is the principal
compression C[I,I], not the corresponding precision block. For
the original full precision Q and its actual inverse C, the
Schur complement after eliminating actual complementary coordinates
is exactly C[I,I]⁻¹. Completing the square uses the same real
shift for all complex β with positive real part. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def originalSchur944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ) (D:Matrix κ κ ℝ) :=
  A-B*D⁻¹*Bᴴ

theorem originalSchurInverse944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef) (C:Matrix (ι⊕κ) (ι⊕κ) ℝ)
    (hC:fromBlocks A B Bᴴ D*C=1) :
    originalSchur944 A B D=(C.toBlocks₁₁)⁻¹ := by
  have hc:=hC
  rw [←fromBlocks_toBlocks C,fromBlocks_multiply,←fromBlocks_one] at hc
  have h1:A*C.toBlocks₁₁+B*C.toBlocks₂₁=1:=by
    have h:=congrArg Matrix.toBlocks₁₁ hc
    simpa only [Matrix.toBlocks_fromBlocks₁₁] using h
  have h2:Bᴴ*C.toBlocks₁₁+D*C.toBlocks₂₁=0:=by
    have h:=congrArg Matrix.toBlocks₂₁ hc
    simpa only [Matrix.toBlocks_fromBlocks₂₁] using h
  have h3:C.toBlocks₂₁=-(D⁻¹*Bᴴ*C.toBlocks₁₁):=by
    have h:=congrArg (fun X:Matrix κ ι ℝ=>D⁻¹*X) h2
    change D⁻¹*(Bᴴ*C.toBlocks₁₁+D*C.toBlocks₂₁)=D⁻¹*0 at h
    rw [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.nonsing_inv_mul D hD.det_pos.ne'.isUnit,Matrix.one_mul,Matrix.mul_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have h4:originalSchur944 A B D*C.toBlocks₁₁=1:=by
    unfold originalSchur944
    rw [Matrix.sub_mul]
    rw [h3,Matrix.mul_neg] at h1
    calc
      _=A*C.toBlocks₁₁-(B*(D⁻¹*Bᴴ*C.toBlocks₁₁)) :=by simp only [Matrix.mul_assoc]
      _=1:=by simpa [sub_eq_add_neg] using h1
  exact (Matrix.inv_eq_left_inv h4).symm

theorem originalSchurPositive944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef) (C:Matrix (ι⊕κ) (ι⊕κ) ℝ)
    (hQ:(fromBlocks A B Bᴴ D).PosDef)
    (hC:fromBlocks A B Bᴴ D*C=1) :
    (originalSchur944 A B D).PosDef := by
  have hc:C.PosDef:=by
    rw [←Matrix.inv_eq_right_inv hC]
    exact hQ.inv
  have hp:=originalSelectedCovariancePD944 C hc (Function.Embedding.inl)
  rw [originalSchurInverse944 A B D hD C hC]
  exact hp.inv

omit [DecidableEq ι] in
theorem originalSchurSquare944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef) (x:ι→ℝ) (y:κ→ℝ) :
    originalRealQuadratic944 (fromBlocks A B Bᴴ D) (Sum.elim x y) =
      originalRealQuadratic944 (originalSchur944 A B D) x +
      originalRealQuadratic944 D ((D⁻¹*Bᴴ)*ᵥx+y) := by
  letI := hD.isUnit.invertible
  simp only [originalSchur944,originalRealQuadratic944,dotProduct_mulVec]
  exact (schur_complement_eq₂₂ A B x y hD.1).trans (add_comm _ _)

#print axioms originalSchurInverse944
#print axioms originalSchurPositive944
#print axioms originalSchurSquare944
end
end XuGap
end

/-! Exact source body port: XuGap.OriginalMarkedComplexMarginal944 (see manifest). -/
section
/-! Original Spin Gaussian §2 selected marginal: exact complex
normalized Lebesgue Gaussian integrates unused actual coordinates
first. The shift is real, independent of complex b=β/y, and the
retained precision is the inverse of the SAME original covariance
compression. Thus no analytic-continuation or alternate density
hypothesis is needed at this finite Gaussian step. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem originalComplexMarginalUnnormalized944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef) (b:ℂ) (x:ι→ℝ) :
    (∫ y:κ→ℝ,Complex.exp (-b*(originalRealQuadratic944 (fromBlocks A B Bᴴ D) (Sum.elim x y):ℂ)/2)) =
      Complex.exp (-b*(originalRealQuadratic944 (originalSchur944 A B D) x:ℂ)/2) *
      originalComplexPartition944 D b := by
  simp_rw [originalSchurSquare944 A B D hD]
  let a:ℂ:=Complex.exp (-b*(originalRealQuadratic944 (originalSchur944 A B D) x:ℂ)/2)
  let f:=fun y:κ→ℝ=>Complex.exp (-b*(originalRealQuadratic944 D y:ℂ)/2)
  have eq (y:κ→ℝ):
      Complex.exp (-b*((originalRealQuadratic944 (originalSchur944 A B D) x+
        originalRealQuadratic944 D ((D⁻¹*Bᴴ)*ᵥx+y)):ℂ)/2)=
      a*f ((D⁻¹*Bᴴ)*ᵥx+y) := by
    dsimp [a,f]
    rw [←Complex.exp_add]
    congr 1;ring
  push_cast
  simp_rw [eq]
  rw [integral_const_mul]
  change a*(∫ y,f ((D⁻¹*Bᴴ)*ᵥx+y))=a*(∫ y,f y)
  rw [integral_add_left_eq_self]

theorem originalComplexBlockIntegrable944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hQ:(fromBlocks A B Bᴴ D).PosDef) (b:ℂ) (hb:0<b.re) :
    Integrable (fun z:ι⊕κ→ℝ=>Complex.exp (-b*(originalRealQuadratic944 (fromBlocks A B Bᴴ D) z:ℂ)/2)) := by
  by_contra h
  have h0:=integral_undef h
  have hp:0<‖originalComplexPartition944 (fromBlocks A B Bᴴ D) b‖:=(originalComplexPartitionCompare944 _ hQ b hb).1
  unfold originalComplexPartition944 at hp
  rw [h0,norm_zero] at hp
  exact (lt_irrefl _ hp)

theorem originalComplexPartitionFactor944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef)
    (hQ:(fromBlocks A B Bᴴ D).PosDef) (b:ℂ) (hb:0<b.re) :
    originalComplexPartition944 (fromBlocks A B Bᴴ D) b=
      originalComplexPartition944 (originalSchur944 A B D) b*originalComplexPartition944 D b := by
  let f:=fun z:ι⊕κ→ℝ=>Complex.exp (-b*(originalRealQuadratic944 (fromBlocks A B Bᴴ D) z:ℂ)/2)
  let E:((ι⊕κ)→ℝ) ≃ᵐ ((ι→ℝ)×(κ→ℝ)):=MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ)
  have hp:=volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι⊕κ=>ℝ)
  have hf:Integrable f:=originalComplexBlockIntegrable944 A B D hQ b hb
  have hprod:Integrable (fun z:(ι→ℝ)×(κ→ℝ)=>f (Sum.elim z.1 z.2)) (volume.prod volume):=by
    rw [←Measure.volume_eq_prod]
    exact (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding E.symm)).2 hf
  have hchange:(∫ z,f z)=(∫ z:(ι→ℝ)×(κ→ℝ),f (Sum.elim z.1 z.2) ∂volume.prod volume):=by
    rw [←Measure.volume_eq_prod]
    exact (hp.integral_comp' f).symm
  change (∫ z,f z)=_
  rw [hchange,integral_prod _ hprod]
  simp only [f]
  simp_rw [originalComplexMarginalUnnormalized944 A B D hD b]
  rw [integral_mul_const]
  rfl

/-- Original retained principal covariance determines the exact
normalized marginal, all complementary coordinates integrated
against the SAME original complex density. -/
theorem originalComplexMarginalNormalized944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef)
    (C:Matrix (ι⊕κ) (ι⊕κ) ℝ)
    (hQ:(fromBlocks A B Bᴴ D).PosDef)
    (hC:fromBlocks A B Bᴴ D*C=1) (b:ℂ) (hb:0<b.re) (x:ι→ℝ) :
    (∫ y:κ→ℝ,Complex.exp (-b*(originalRealQuadratic944 (fromBlocks A B Bᴴ D) (Sum.elim x y):ℂ)/2)/
        originalComplexPartition944 (fromBlocks A B Bᴴ D) b) =
      Complex.exp (-b*(originalRealQuadratic944 (C.toBlocks₁₁)⁻¹ x:ℂ)/2)/
        originalComplexPartition944 (C.toBlocks₁₁)⁻¹ b := by
  rw [integral_div,originalComplexMarginalUnnormalized944 A B D hD b,
    originalComplexPartitionFactor944 A B D hD hQ b hb]
  have hd:originalComplexPartition944 D b≠0:=norm_pos_iff.mp (originalComplexPartitionCompare944 D hD b hb).1
  have hs:originalComplexPartition944 (originalSchur944 A B D) b≠0:=
    norm_pos_iff.mp (originalComplexPartitionCompare944 _ (originalSchurPositive944 A B D hD C hQ hC) b hb).1
  have eq:=originalSchurInverse944 A B D hD C hC
  rw [←eq]
  field_simp [hd,hs]


#print axioms originalComplexMarginalUnnormalized944
#print axioms originalComplexBlockIntegrable944
#print axioms originalComplexPartitionFactor944
#print axioms originalComplexMarginalNormalized944
end
end XuGap
end

/-! Exact source body port: XuGap.OriginalMarkedJoinedGaussianFactor944 (see manifest). -/
section
/-! Actual two components of the original (11.9) first gas. The
single joint complex Gaussian selected covariance is literally the
same #1589 w.cov; its cross blocks vanish by complete joined
support. Hence the actual Gaussian density factors on those two
component rosters, with each normalization from its true block. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open XuGap.Sprint19
variable {I₁ I₂ G R V C Label:Type}
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  [DecidableEq G] [Fintype R] [Fintype V] [DecidableEq C]

omit [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
theorem originalJoinedMarkedCovBlock944 (w:Windows (I₁⊕I₂) G) (A:Rows G R)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:(I₁⊕I₂)→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical)
    (h:∀ i:I₁,∀ j:I₂,p (owner (.inl i))≠p (owner (.inr j))):
    w.cov A=fromBlocks (w.cov A).toBlocks₁₁ 0 0 (w.cov A).toBlocks₂₂:=by
  exact originalActualJoinedCovarianceBlocks944 w
    (originalJoinedMarkedWindow944 w a p hp owner hW) A h

theorem originalJoinedMarkedPrecisionBlock944 (w:Windows (I₁⊕I₂) G) (A:Rows G R)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:(I₁⊕I₂)→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical)
    (h:∀ i:I₁,∀ j:I₂,p (owner (.inl i))≠p (owner (.inr j)))
    (hC:(w.cov A).PosDef):
    (w.cov A)⁻¹=fromBlocks ((w.cov A).toBlocks₁₁)⁻¹ 0 0 ((w.cov A).toBlocks₂₂)⁻¹:=by
  let C0:=w.cov A
  have hB:C0=fromBlocks C0.toBlocks₁₁ 0 0 C0.toBlocks₂₂:=
    originalJoinedMarkedCovBlock944 w A a p hp owner hW h
  have h1:C0.toBlocks₁₁.PosDef:=originalSelectedCovariancePD944 C0 hC (Function.Embedding.inl)
  have h2:C0.toBlocks₂₂.PosDef:=originalSelectedCovariancePD944 C0 hC (Function.Embedding.inr)
  change C0⁻¹=fromBlocks C0.toBlocks₁₁⁻¹ 0 0 C0.toBlocks₂₂⁻¹
  apply Matrix.inv_eq_right_inv
  conv_lhs => lhs; rw [hB]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.mul_nonsing_inv _ h1.det_pos.ne'.isUnit,
    Matrix.mul_nonsing_inv _ h2.det_pos.ne'.isUnit,Matrix.fromBlocks_one]

theorem originalJoinedMarkedGaussianFactor944 (w:Windows (I₁⊕I₂) G) (A:Rows G R)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:(I₁⊕I₂)→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical)
    (h:∀ i:I₁,∀ j:I₂,p (owner (.inl i))≠p (owner (.inr j)))
    (hC:(w.cov A).PosDef) (b:ℂ) (hb:0<b.re)
    (x:I₁→ℝ) (y:I₂→ℝ):
    let Q:=(w.cov A)⁻¹
    let Q1:=((w.cov A).toBlocks₁₁)⁻¹
    let Q2:=((w.cov A).toBlocks₂₂)⁻¹
    Complex.exp (-b*(originalRealQuadratic944 Q (Sum.elim x y):ℂ)/2) /
        originalComplexPartition944 Q b =
      (Complex.exp (-b*(originalRealQuadratic944 Q1 x:ℂ)/2) /
        originalComplexPartition944 Q1 b) *
      (Complex.exp (-b*(originalRealQuadratic944 Q2 y:ℂ)/2) /
        originalComplexPartition944 Q2 b):=by
  intro Q Q1 Q2
  have hB:Q=fromBlocks Q1 0 0 Q2:=originalJoinedMarkedPrecisionBlock944 w A a p hp owner hW h hC
  have hQ:Q.PosDef:=hC.inv
  have h2:Q2.PosDef:=(originalSelectedCovariancePD944 _ hC (Function.Embedding.inr)).inv
  have hBQ:(fromBlocks Q1 (0:Matrix I₁ I₂ ℝ) (0:Matrix I₂ I₁ ℝ) Q2).PosDef:=hB ▸ hQ
  have hp0:=originalComplexPartitionFactor944 Q1 (0:Matrix I₁ I₂ ℝ) Q2 h2
    (by simpa using hBQ) b hb
  have hs:originalSchur944 Q1 (0:Matrix I₁ I₂ ℝ) Q2=Q1:=by simp [originalSchur944]
  rw [hs,Matrix.conjTranspose_zero] at hp0
  have hpart:originalComplexPartition944 Q b=
      originalComplexPartition944 Q1 b*originalComplexPartition944 Q2 b:=by rw [hB,hp0]
  have he:=originalSchurSquare944 Q1 (0:Matrix I₁ I₂ ℝ) Q2 h2 x y
  rw [hs,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mulVec,zero_add] at he
  have hquad:originalRealQuadratic944 Q (Sum.elim x y)=
      originalRealQuadratic944 Q1 x+originalRealQuadratic944 Q2 y:=by rw [hB,he]
  rw [hquad,hpart,←mul_div_mul_comm]
  push_cast
  rw [←Complex.exp_add]
  congr 2
  ring

#print axioms originalJoinedMarkedCovBlock944
#print axioms originalJoinedMarkedPrecisionBlock944
#print axioms originalJoinedMarkedGaussianFactor944
end XuGap.MagneticGrid
end

/-! Exact source body port: XuGap.OriginalMarkedJoinedGaussianIntegral944 (see manifest). -/
section
/-! Original (11.9) first component gas: two actual held-sector
coefficient functions integrate independently ONLY after the true
complete support graph gives zero selected Gaussian cross entries.
Actual absolute integrability is explicit, signed complex reads
are never treated as probabilities. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset MeasureTheory
open XuGap.Sprint19
variable {I₁ I₂ G R V C Label:Type}
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  [DecidableEq G] [Fintype R] [Fintype V] [DecidableEq C]

def originalJoinedDensity944 {I:Type} [Fintype I] [DecidableEq I]
    (Q:Matrix I I ℝ) (b:ℂ) (x:I→ℝ):ℂ :=
  Complex.exp (-b*(originalRealQuadratic944 Q x:ℂ)/2) /
    originalComplexPartition944 Q b

theorem originalJoinedMarkedGaussianIntegral944
    (w:Windows (I₁⊕I₂) G) (A:Rows G R)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:(I₁⊕I₂)→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical)
    (h:∀ i:I₁,∀ j:I₂,p (owner (.inl i))≠p (owner (.inr j)))
    (hC:(w.cov A).PosDef) (b:ℂ) (hb:0<b.re)
    (f:(I₁→ℝ)→ℂ) (g:(I₂→ℝ)→ℂ)
    (hf:Integrable (fun x=>originalJoinedDensity944 ((w.cov A).toBlocks₁₁)⁻¹ b x*f x))
    (hg:Integrable (fun y=>originalJoinedDensity944 ((w.cov A).toBlocks₂₂)⁻¹ b y*g y)):
    (∫ z:(I₁⊕I₂)→ℝ,originalJoinedDensity944 (w.cov A)⁻¹ b z *
      (f (fun i=>z (.inl i))*g (fun j=>z (.inr j)))) =
      (∫ x,originalJoinedDensity944 ((w.cov A).toBlocks₁₁)⁻¹ b x*f x) *
      (∫ y,originalJoinedDensity944 ((w.cov A).toBlocks₂₂)⁻¹ b y*g y) :=by
  let F:=fun z:(I₁⊕I₂)→ℝ=>originalJoinedDensity944 (w.cov A)⁻¹ b z *
      (f (fun i=>z (.inl i))*g (fun j=>z (.inr j)))
  let f1:=fun x=>originalJoinedDensity944 ((w.cov A).toBlocks₁₁)⁻¹ b x*f x
  let g1:=fun y=>originalJoinedDensity944 ((w.cov A).toBlocks₂₂)⁻¹ b y*g y
  let E:((I₁⊕I₂)→ℝ) ≃ᵐ ((I₁→ℝ)×(I₂→ℝ)):=
    MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ)
  have hmeasure:=volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : I₁⊕I₂=>ℝ)
  have he(x:I₁→ℝ)(y:I₂→ℝ):F (Sum.elim x y)=f1 x*g1 y:=by
    dsimp [F,f1,g1,originalJoinedDensity944]
    rw [originalJoinedMarkedGaussianFactor944 w A a p hp owner hW h hC b hb x y]
    ring
  have hchange:(∫ z,F z)=(∫ z:(I₁→ℝ)×(I₂→ℝ),F (Sum.elim z.1 z.2) ∂volume.prod volume):=by
    rw [←Measure.volume_eq_prod]
    exact (hmeasure.integral_comp' F).symm
  have hprod:Integrable (fun z:(I₁→ℝ)×(I₂→ℝ)=>F (Sum.elim z.1 z.2)) (volume.prod volume):=by
    simp_rw [he]
    exact hf.mul_prod hg
  change (∫ z,F z)=(∫ x,f1 x)*(∫ y,g1 y)
  rw [hchange]
  simp_rw [he]
  exact integral_prod_mul f1 g1

#print axioms originalJoinedMarkedGaussianIntegral944
end XuGap.MagneticGrid
end

/-! Exact source body port: XuGap.OriginalMarkedComplexCover944 (see manifest). -/
section
/-! The original (3) modulus multiplier is paid per actual cover,
not per unbounded ambient coordinate count. Count d≤C(1+b)^4 m
with b≤(log y)^2+1, t=1+log y≥1, gives explicit local reserve
729C/t^52. No new volume-dependent rate. -/
namespace XuGap
set_option maxHeartbeats 800000

theorem originalComplexCoverReserve944 {t b C m d:ℝ}
    (ht:1≤t) (hb:0≤b) (hC:0≤C) (hm:0≤m)
    (hbt:b≤(t-1)^2+1) (hd:d≤C*(1+b)^4*m) :
    9*d/t^60≤(729*C/t^52)*m := by
  have hbt':1+b≤3*t^2:=by nlinarith
  have hb4:(1+b)^4≤(3*t^2)^4:=pow_le_pow_left₀ (by linarith) hbt' _
  have htop:d≤C*(3*t^2)^4*m:=hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb4 hC) hm)
  have hp:0<t^60:=by positivity
  calc
    _≤9*(C*(3*t^2)^4*m)/t^60:=div_le_div_of_nonneg_right (by linarith) hp.le
    _=_:=by field_simp [show t≠0 by linarith]; ring

theorem originalComplexCoverPaid944 (β:ℂ) (hβ:0<β.re)
    {t b C m d:ℝ} (ht:1≤t) (hb:0≤b) (hC:0≤C) (hm:0≤m) (hd0:0≤d)
    (hbt:b≤(t-1)^2+1) (hd:d≤C*(1+b)^4*m)
    (hstrip:|β.im|/β.re≤6/t^30) :
    (‖β‖/β.re)^(d/2)≤Real.exp ((729*C/t^52)*m) :=
  (originalComplexCoverFactor944 β hβ hd0 hstrip).trans
    (Real.exp_le_exp.mpr (originalComplexCoverReserve944 ht hb hC hm hbt hd))

#print axioms originalComplexCoverReserve944
#print axioms originalComplexCoverPaid944
end XuGap
end

/-! Exact source body port: OriginalActualFullIncidentMatchingIntegrated851Port (see manifest). -/
section
/-! Original (11.1) actual full incident endpoint halo, generalizing the
single-site proof. Fine plaquette seeds use ALL projected vertices,
noise bonds both endpoints; output flag singleton. Physical labels own
one true component, with each mandatory and frozen product once. -/
namespace XuGap.NativeSchwartz
noncomputable section
open XuGap
open scoped BigOperators
variable {X Seed Label L : Type} [PseudoMetricSpace X] [Fintype X]
    [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L]

def originalFullSeedHalo851 (sites:Seed→Finset X) (r:ℝ) (s:Seed):Finset X := by
  classical
  exact Finset.univ.filter fun x=>∃ y∈sites s, dist x y≤500*r

def originalFullMandatoryNear851 (sites:Seed→Finset X) (r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851) (anchors:Label→Finset X)
    (l:Label) (s:Seed) : Prop :=
  ∃ x∈anchors l,∃ y∈sites s,dist x y≤(kind l).radius*r

omit [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryReadInside851
    (sites:Seed→Finset X) (r:ℝ) (hr:0≤r) (kind:Label→OriginalShortMandatoryKind851)
    (anchors read:Label→Finset X)
    (hRead:∀ l x,x∈anchors l→∀ y,y∈read l→dist y x≤38*r)
    (l:Label)(s:Seed)(h:originalFullMandatoryNear851 sites r kind anchors l s):
    read l⊆originalFullSeedHalo851 sites r s:=by
  classical
  intro z hz
  obtain ⟨x,hx,y,hy,hxy⟩:=h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,y,hy,?_⟩
  have hk:=mul_le_mul_of_nonneg_right (originalShortMandatoryRadius851 (kind l)).2 hr
  linarith [dist_triangle z x y,hRead l x hx z hz]

omit [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryOwnerJoin851
    (sites:Seed→Finset X) (r:ℝ) (hr:0≤r) (kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)
    (hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (l:Label)(s t:Seed)
    (hs:originalFullMandatoryNear851 sites r kind anchors l s)
    (ht:originalFullMandatoryNear851 sites r kind anchors l t):
    (mixedPackingGraph944 (originalFullSeedHalo851 sites r)).Reachable s t:=by
  classical
  by_cases he:s=t
  · rw [he]
  obtain ⟨x,hx,y,hy,hxy⟩:=hs
  obtain ⟨u,hu,v,hv,huv⟩:=ht
  have hk:=mul_le_mul_of_nonneg_right (originalShortMandatoryRadius851 (kind l)).2 hr
  have h1:x∈originalFullSeedHalo851 sites r s := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,y,hy,by linarith⟩
  have h2:x∈originalFullSeedHalo851 sites r t := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,v,hv,by linarith [dist_triangle x u v,hDiam l x hx u hu]⟩
  have ha:(mixedPackingGraph944 (originalFullSeedHalo851 sites r)).Adj s t:=
    ⟨he,fun hd=>(Finset.disjoint_left.mp hd) h1 h2⟩
  exact ha.reachable

abbrev originalFullSeedComponent851 (sites:Seed→Finset X)(r:ℝ):Type:=
  (mixedPackingGraph944 (originalFullSeedHalo851 sites r)).ConnectedComponent
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
def originalFullSeedOwner851 (sites:Seed→Finset X)(r:ℝ)(s:Seed):originalFullSeedComponent851 sites r:=
  (mixedPackingGraph944 (originalFullSeedHalo851 sites r)).connectedComponentMk s

def originalFullMandatoryQueries851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)
    (c:originalFullSeedComponent851 sites r):Finset Label:=by
  classical
  exact Finset.univ.filter fun l=>∃ s,originalFullSeedOwner851 sites r s=c ∧
    originalFullMandatoryNear851 sites r kind anchors l s

def originalFullMandatoryAll851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X):Finset Label:=by
  classical
  exact Finset.univ.filter fun l=>∃ s,originalFullMandatoryNear851 sites r kind anchors l s

omit [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryQueryMem851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)
    (c:originalFullSeedComponent851 sites r)(l:Label):
    l∈originalFullMandatoryQueries851 sites r kind anchors c ↔
      ∃ s,originalFullSeedOwner851 sites r s=c ∧ originalFullMandatoryNear851 sites r kind anchors l s:=by
  classical
  simp [originalFullMandatoryQueries851]

omit [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryQueriesDisjoint851 (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)
    (hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (c d:originalFullSeedComponent851 sites r)(hcd:c≠d):
    Disjoint (originalFullMandatoryQueries851 sites r kind anchors c)
      (originalFullMandatoryQueries851 sites r kind anchors d):=by
  classical
  rw [Finset.disjoint_left]
  intro l hl hd
  obtain ⟨s,hs,hn⟩:=(originalFullMandatoryQueryMem851 sites r kind anchors c l).mp hl
  obtain ⟨t,ht,hn'⟩:=(originalFullMandatoryQueryMem851 sites r kind anchors d l).mp hd
  have he:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=
    SimpleGraph.ConnectedComponent.eq.mpr (originalFullMandatoryOwnerJoin851 sites r hr kind anchors hDiam l s t hn hn')
  exact hcd (hs.symm.trans (he.trans ht))

omit [DecidableEq L] in
 theorem originalFullMandatoryGeneratorUnion851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X):
    (Finset.univ.image (originalFullSeedOwner851 sites r)).biUnion
      (originalFullMandatoryQueries851 sites r kind anchors)=originalFullMandatoryAll851 sites r kind anchors:=by
  classical
  ext l
  simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and,
    originalFullMandatoryQueryMem851,originalFullMandatoryAll851,Finset.mem_filter]
  constructor
  · rintro ⟨c,_,s,_,hs⟩
    exact ⟨s,hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨originalFullSeedOwner851 sites r s,⟨s,rfl⟩,s,rfl,hs⟩

omit [DecidableEq L] in
 theorem originalFullMandatoryGeneratorProduct851 {M:Type*}[CommMonoid M]
    (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)(hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (F:Label→M):
    (∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),
      ∏ l∈originalFullMandatoryQueries851 sites r kind anchors c,F l)=
      ∏ l∈originalFullMandatoryAll851 sites r kind anchors,F l:=by
  classical
  rw [←originalFullMandatoryGeneratorUnion851 sites r kind anchors]
  symm
  apply Finset.prod_biUnion
  intro a ha b hb h
  exact originalFullMandatoryQueriesDisjoint851 sites r hr kind anchors hDiam a b h

/-- Original frozen normalization factor s_g^-1 is indexed by the
actual inactive fine link, with its projected physical position in
the assigned seed component. This is separate from other numerical
halo-radius factors. Multiple fine links at a site remain distinct. -/
def originalFullFrozenFor851 {L2:Type}
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (c:originalFullSeedComponent851 sites r):Finset L2:=by
  classical
  exact frozen.filter fun l=>∃ s,originalFullSeedOwner851 sites r s=c ∧
    site l∈originalFullSeedHalo851 sites r s
omit [Fintype Label] [DecidableEq Label] [DecidableEq L] in
theorem originalFullFrozenForDisjoint851 {L2:Type}
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (c d:originalFullSeedComponent851 sites r)(h:c≠d):
    Disjoint (originalFullFrozenFor851 sites r frozen site c)
      (originalFullFrozenFor851 sites r frozen site d):=by
  classical
  rw [Finset.disjoint_left]
  intro l hc hd
  obtain ⟨_,s,hs,hxs⟩:=(Finset.mem_filter.mp (show l∈frozen.filter _ from hc))
  obtain ⟨_,t,ht,hxt⟩:=(Finset.mem_filter.mp (show l∈frozen.filter _ from hd))
  have he:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=by
    by_cases hn:s=t
    · rw [hn]
    apply SimpleGraph.ConnectedComponent.eq.mpr
    have ha:(mixedPackingGraph944 (originalFullSeedHalo851 sites r)).Adj s t:=
      ⟨hn,fun hd=>(Finset.disjoint_left.mp hd) hxs hxt⟩
    exact ha.reachable
  exact h (hs.symm.trans (he.trans ht))
omit [Fintype Label] [DecidableEq Label] [DecidableEq L] in
/-- Every literal frozen link belongs to one true seed-component
halo by original sector geometry. Its deficit is extracted once. -/
theorem originalFullFrozenGeneratorUnion851 {L2:Type}[DecidableEq L2]
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (hF:∀ l∈frozen,∃ s,site l∈originalFullSeedHalo851 sites r s):
    (Finset.univ.image (originalFullSeedOwner851 sites r)).biUnion
      (originalFullFrozenFor851 sites r frozen site)=frozen:=by
  classical
  ext l
  constructor
  · intro h
    obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp (show l∈frozen.filter _ from hc)).1
  · intro h
    obtain ⟨s,hs⟩:=hF l h
    apply Finset.mem_biUnion.mpr
    refine ⟨originalFullSeedOwner851 sites r s,Finset.mem_image.mpr ⟨s,Finset.mem_univ s,rfl⟩,?_⟩
    change l∈frozen.filter _
    exact Finset.mem_filter.mpr ⟨h,s,rfl,hs⟩
omit [Fintype Label] [DecidableEq Label] [DecidableEq L] in
theorem originalFullFrozenGeneratorProduct851 {L2 M:Type}[DecidableEq L2][CommMonoid M]
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (hF:∀ l∈frozen,∃ s,site l∈originalFullSeedHalo851 sites r s)(F:L2→M):
    (∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),
       ∏ l∈originalFullFrozenFor851 sites r frozen site c,F l)=∏ l∈frozen,F l:=by
  classical
  calc
    _=∏ l∈(Finset.univ.image (originalFullSeedOwner851 sites r)).biUnion
        (originalFullFrozenFor851 sites r frozen site),F l:=by
      symm
      apply Finset.prod_biUnion
      intro a ha b hb h
      exact originalFullFrozenForDisjoint851 sites r frozen site a b h
    _=_:=by rw [originalFullFrozenGeneratorUnion851 sites r frozen site hF]

#print axioms originalFullFrozenGeneratorProduct851
#print axioms originalFullMandatoryReadInside851
#print axioms originalFullMandatoryOwnerJoin851
#print axioms originalFullMandatoryQueriesDisjoint851
#print axioms originalFullMandatoryGeneratorProduct851
end
end XuGap.NativeSchwartz

/-! Literal actual compulsory query roster, not arbitrary chosen owner
partition. The full signed coefficient uses each generated owner query
once and actual selected optional ratio indices. The rare support is an
actual implication on the selected raw variant, not an added event. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
open XuGap
variable {X Seed Label L γ ι κ χ : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L] [Fintype γ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [Fintype χ]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _

/-- True complete selected finite payload before integration, with actual
mandatory queries generated by the original typed halo; optional `base`
is the remaining selected occurrence list excluding compulsory frozen factors, and
signed matching. `score` may be one genuine derivative placement. -/
def originalFullSelectedActualPayload851
    (sites : Seed→Finset X) (r : ℝ) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X) (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (frozenFactor : L→(ι→ℝ)→ℂ)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ) (z : ι→ℝ) : ℂ :=
    ((∏ l ∈ originalFullMandatoryAll851 sites r kind anchors, mandatory l z) *
      (∏ l∈frozen, frozenFactor l z)) * (∏ g, ratio g z) * base z * score z

omit [Fintype ι] [DecidableEq ι] in
/-- Exact physical sector owner product envelope, before (12.9); the
owner primitive estimate is on the full compulsory product (11.5).
No independent `henv` assumption is made for the signed payload. -/
theorem originalFullSelectedActualPayloadEnvelope851
    (sites : Seed→Finset X) (r : ℝ) (hr : 0≤r) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X)
    (hdiam : ∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (site : L→X) (frozenFactor : L→(ι→ℝ)→ℂ)
    (hfrozen : ∀ l∈frozen, ∃ s, site l∈originalFullSeedHalo851 sites r s)
    (ratio : γ→(ι→ℝ)→ℂ)
    (base score : (ι→ℝ)→ℂ)
    (ownerPrice : originalFullSeedComponent851 sites r→ℝ)
    (F : γ→(ι→ℝ)→ℝ) (P : (ι→ℝ)→ℝ) (B₀ : ℝ)
    (howner0 : ∀ c,0≤ownerPrice c) (hF0 : ∀ g z,0≤F g z)
    (_hP0 : ∀ z,0≤P z) (hB₀ : 0≤B₀)
    (howner : ∀ c z, ‖(∏ l ∈ originalFullMandatoryQueries851 sites r kind anchors c, mandatory l z) *
      (∏ l ∈ originalFullFrozenFor851 sites r frozen site c, frozenFactor l z)‖≤ownerPrice c)
    (hratio : ∀ g z,‖ratio g z‖≤F g z) (hbase : ∀ z,‖base z‖≤B₀)
    (hscore : ∀ z,‖score z‖≤P z)
    (e : κ×χ↪ι) (R : ℝ)
    (hrare : ∀ z, ¬ (∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2) → base z=0)
    (z : ι→ℝ) :
    let B := (∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c)*B₀
    ENNReal.ofReal ‖originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score z‖ ≤
      ENNReal.ofReal (B*(∏ g,F g z)*P z)*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z) := by
  classical
  intro B
  by_cases he : ∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2
  · have hown : ‖(∏ l ∈ originalFullMandatoryAll851 sites r kind anchors, mandatory l z) *
        (∏ l∈frozen,frozenFactor l z)‖ ≤
        ∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c := by
      rw [←originalFullMandatoryGeneratorProduct851 sites r hr kind anchors hdiam (fun l=>mandatory l z),
        ←originalFullFrozenGeneratorProduct851 sites r frozen site hfrozen (fun l=>frozenFactor l z),
        ←Finset.prod_mul_distrib,norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun c _=>howner c z)
    have hrat : ‖∏ g,ratio g z‖≤∏ g,F g z := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio g z)
    have hfprod : 0≤∏ g,F g z := Finset.prod_nonneg fun g _=>hF0 g z
    have hownprod : 0≤∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c :=
      Finset.prod_nonneg fun c _=>howner0 c
    simp only [Set.indicator_of_mem (show z∈{z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2} from he),mul_one]
    apply ENNReal.ofReal_le_ofReal
    unfold originalFullSelectedActualPayload851
    simp only [norm_mul]
    calc
      _ ≤ (((∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c)*(∏ g,F g z))*B₀)*P z := by
        rw [norm_mul] at hown
        have hA := mul_le_mul hown hrat (norm_nonneg _) hownprod
        have hB := mul_le_mul hA (hbase z) (norm_nonneg _) (mul_nonneg hownprod hfprod)
        exact mul_le_mul hB (hscore z) (norm_nonneg _) (mul_nonneg (mul_nonneg hownprod hfprod) hB₀)
      _= B*(∏ g,F g z)*P z := by dsimp [B]; ring
  · simp [originalFullSelectedActualPayload851,hrare z he]

#print axioms originalFullSelectedActualPayloadEnvelope851
end XuGap.NativeSchwartz

/-! Original (11.5) quantitative compulsory owner price on its literal
mandatory and frozen query lists. Energy rows share the same β and
true six-family affine-subtracted scalar values; the original geometric
seed-energy allocation is used before including the annular loss.
Other compulsory factors and frozen deficits cost one positive owner
price, not one independent rare event. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset XuGap
variable {X Seed Label L : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _

/-- Actual energy channels are the raw action and its selected affine
subtraction. The sign and physical channel weights are in E(l). -/
def originalFullSelectedEnergyKind851 : OriginalShortMandatoryKind851→Bool
  | .residualAction | .affineRow => true
  | _ => false

def originalFullCompulsoryOwnerEnergyRows851 (sites : Seed→Finset X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalFullSeedComponent851 sites r) : Finset Label :=
  (originalFullMandatoryQueries851 sites r kind anchors owner).filter
    (fun l=> originalFullSelectedEnergyKind851 (kind l))

def originalFullCompulsoryOwnerRestRows851 (sites : Seed→Finset X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalFullSeedComponent851 sites r) : Finset Label :=
  (originalFullMandatoryQueries851 sites r kind anchors owner).filter
    (fun l=> ¬originalFullSelectedEnergyKind851 (kind l))

/-- Literal factor for each generated physical label before integration. -/
def originalFullCompulsoryOwnerFactor851 (kind : Label→OriginalShortMandatoryKind851)
    (β : ℂ) (E : Label→ℝ) (rest : Label→ℂ) (l : Label) : ℂ :=
  if originalFullSelectedEnergyKind851 (kind l) then Complex.exp (-β*(E l:ℂ)) else rest l

/-- Exact complex norm of the energy product and the original remaining
mandatory/frozen functions, each actual label once. -/
theorem originalFullCompulsoryOwnerProductNorm851 (sites : Seed→Finset X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalFullSeedComponent851 sites r) (β : ℂ)
    (E : Label→ℝ) (rest : Label→ℂ) (frozen : Finset L) (site : L→X) (frozenFactor : L→ℂ) :
    ‖(∏ l∈originalFullMandatoryQueries851 sites r kind anchors owner,
         originalFullCompulsoryOwnerFactor851 kind β E rest l)*
       (∏ l∈originalFullFrozenFor851 sites r frozen site owner,frozenFactor l)‖ =
      Real.exp (-β.re*(∑ l∈originalFullCompulsoryOwnerEnergyRows851 sites r kind anchors owner,E l)) *
      (‖∏ l∈originalFullCompulsoryOwnerRestRows851 sites r kind anchors owner,rest l‖ *
       ‖∏ l∈originalFullFrozenFor851 sites r frozen site owner,frozenFactor l‖) := by
  classical
  let A := originalFullCompulsoryOwnerEnergyRows851 sites r kind anchors owner
  let B := originalFullCompulsoryOwnerRestRows851 sites r kind anchors owner
  let S := originalFullMandatoryQueries851 sites r kind anchors owner
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro l hl hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hl).2
  have hu : A∪B=S := by
    ext l
    simp only [A,B,S,originalFullCompulsoryOwnerEnergyRows851,originalFullCompulsoryOwnerRestRows851,
      Finset.mem_union,Finset.mem_filter]
    tauto
  have hA : ∏ l∈A, originalFullCompulsoryOwnerFactor851 kind β E rest l =
      ∏ l∈A, Complex.exp (-β*(E l:ℂ)) := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [originalFullCompulsoryOwnerFactor851,(Finset.mem_filter.mp hl).2]
  have hB : ∏ l∈B, originalFullCompulsoryOwnerFactor851 kind β E rest l =
      ∏ l∈B,rest l := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [originalFullCompulsoryOwnerFactor851,(Finset.mem_filter.mp hl).2]
  change ‖(∏ l∈S,originalFullCompulsoryOwnerFactor851 kind β E rest l)*
    (∏ l∈originalFullFrozenFor851 sites r frozen site owner,frozenFactor l)‖ = _
  rw [←hu,Finset.prod_union hd,hA,hB,←Complex.exp_sum,←Finset.mul_sum,norm_mul,norm_mul,Complex.norm_exp]
  rw [←Complex.ofReal_sum]
  simp [A,B,mul_assoc,Complex.mul_re]

/-- Actual numerical howner, with the original inner seed energy
allocation and one annular loss and one remaining owner log price.
All scalar input values belong to one literal owner product above. -/
theorem originalFullCompulsoryOwnerPrice851 (sites : Seed→Finset X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalFullSeedComponent851 sites r) (β : ℂ) (hβ : 0≤β.re)
    (E : Label→ℝ) (rest : Label→ℂ) (frozen : Finset L) (site : L→X) (frozenFactor : L→ℂ)
    (m h p q J : ℕ) (hm : h≤m) (hq : q≤J*(p+h))
    (t T α b γ C δ c Ein annulus overhead : ℝ)
    (ht : 0<t) (hc : 0≤c) (ha : c≤α) (hg : c*(J:ℝ)≤γ)
    (hb : (c+C+c*(J:ℝ))*t≤b*T)
    (hInner : α*t^2*((m:ℝ)-(h:ℝ))+b*t*T*(h:ℝ)+γ*t^2*(p:ℝ)-
      C*t^2*(h:ℝ)-δ*t^2*((m:ℝ)+(q:ℝ)) ≤ Ein)
    (hEnergy : Ein-annulus ≤ ∑ l∈originalFullCompulsoryOwnerEnergyRows851 sites r kind anchors owner,E l)
    (hOverhead : ‖∏ l∈originalFullCompulsoryOwnerRestRows851 sites r kind anchors owner,rest l‖ *
      ‖∏ l∈originalFullFrozenFor851 sites r frozen site owner,frozenFactor l‖ ≤ Real.exp overhead) :
    ‖(∏ l∈originalFullMandatoryQueries851 sites r kind anchors owner,
         originalFullCompulsoryOwnerFactor851 kind β E rest l)*
       (∏ l∈originalFullFrozenFor851 sites r frozen site owner,frozenFactor l)‖ ≤
      Real.exp (-β.re*((c-δ)*t^2*((m:ℝ)+(q:ℝ))-annulus)+overhead) := by
  rw [originalFullCompulsoryOwnerProductNorm851]
  have hseed:=originalSeedEnergyAllocation944 m h p q J hm hq t T α b γ C δ c Ein ht hc ha hg hb hInner
  have hE : (c-δ)*t^2*((m:ℝ)+(q:ℝ))-annulus≤_ := (sub_le_sub_right hseed annulus).trans hEnergy
  rw [Real.exp_add]
  apply mul_le_mul (Real.exp_le_exp.mpr ?_) hOverhead (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)
  exact mul_le_mul_of_nonpos_left hE (neg_nonpos.mpr hβ)

#print axioms originalFullCompulsoryOwnerProductNorm851
#print axioms originalFullCompulsoryOwnerPrice851
end XuGap.NativeSchwartz
end

/-! The complete signed coefficient is integrated in the same selected
coordinates as the real majorant in (12.9). The coefficient contains
all compulsory fields, tags, scores, and marked occurrences; its
pointwise majorant is an explicit remaining physical source input. -/
namespace XuGap
open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem originalSelectedSignedL1_851
    (Q : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0 < β.re)
    (f : (ι → ℝ) → ℂ) (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) =
      ENNReal.ofReal ((‖β‖ / β.re)^((Fintype.card ι:ℝ)/2)) *
      (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q)) := by
  let Qr := β.re • Q
  let Z := originalGaussianPartition944 Qr
  let c := (‖β‖ / β.re)^((Fintype.card ι:ℝ)/2)
  have hZ : 0 < Z := originalGaussianPartitionPositive944 Qr (originalPositiveCovarianceScale944 hQ hβ)
  have hc : 0 ≤ c := Real.rpow_nonneg (div_nonneg (norm_nonneg _) hβ.le) _
  have hd : Measurable (originalGaussianDensity944 Qr) := by
    unfold originalGaussianDensity944
    have h := originalRealQuadraticMeas944 Qr
    fun_prop
  have hm : Measurable (fun z => ENNReal.ofReal ‖f z‖) := by fun_prop
  have he (z : ι → ℝ) : ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖ =
      ENNReal.ofReal c * ((ENNReal.ofReal Z)⁻¹ * (originalGaussianDensity944 Qr z * ENNReal.ofReal ‖f z‖)) := by
    rw [norm_mul, MagneticGrid.originalJoinedDensity944, originalComplexDensityMagnitude944 Q hQ β hβ]
    change ENNReal.ofReal ((c * (Real.exp (-originalRealQuadratic944 Qr z/2)/Z)) * ‖f z‖) = _
    rw [ENNReal.ofReal_mul (mul_nonneg hc (div_nonneg (Real.exp_pos _).le hZ.le)),
      ENNReal.ofReal_mul hc, ENNReal.ofReal_div_of_pos hZ]
    unfold originalGaussianDensity944
    rw [div_eq_mul_inv]
    ac_rfl
  change (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) =
    ENNReal.ofReal c * (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 Qr)
  simp_rw [he]
  rw [originalGaussianMeasure944, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hd hm]
  have hZn : ENNReal.ofReal Z ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hZ)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hZn)]
  rfl


variable {γ κ χ : Type} [Fintype γ] [Fintype κ] [Fintype χ]

/-- Signed absolute coefficient bound (12.9) on the one complete selected
marginal, including the genuine complex-density cover charge. -/
theorem originalSelectedSignedComponentBound851
    (Q C : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0 < β.re)
    {K D a R B S : ℝ} (hK : 0 < K) (hC : (β.re • Q)*C=1)
    (hcap : (K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha : 0≤a) (has : 2*a≤1/(2*K)) (e : κ×χ↪ι)
    (d : γ→ι→ℝ) (x : γ→ℝ) (F : γ→(ι→ℝ)→ℝ)
    (hd : ∀ g i,0≤d g i) (hx : ∀ g,0≤x g)
    (hD : ∀ g,∑ i,d g i≤D)
    (hsmall : ∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hF : ∀ g z,0≤F g z) (hmF : ∀ g,Measurable (F g))
    (hFbound : ∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k : ℕ) (score bounded : (ι→ℝ)→ℝ) (hS : 0≤S) (hmS : Measurable score)
    (hscore : ∀ z,0≤score z ∧ score z≤S*(1+∑ i,(z i)^2)^k)
    (hB : 0≤B) (hbounded : ∀ z,0≤bounded z ∧ bounded z≤B)
    (f : (ι→ℝ)→ℂ) (hf : Measurable f)
    (henv : ∀ z, ENNReal.ofReal ‖f z‖ ≤
      ENNReal.ofReal (bounded z*(∏ g,F g z)*score z)*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z)) :
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) ≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2)) *
      (ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)) := by
  rw [originalSelectedSignedL1_851 Q hQ β hβ f hf]
  apply mul_le_mul_right
  apply (lintegral_mono henv).trans
  exact originalSelectedGaussianComponent944 C (β.re • Q) hK
    (originalPositiveCovarianceScale944 hQ hβ) hC hcap ha has e d x F hd hx hD hsmall hF hmF
    hFbound k score bounded hS hmS hscore hB hbounded


/-- The actual `Integrable` requirement of joined complex factorization
follows from a finite bound on the one selected real marginal; no
independent complex absolute-integrability hypothesis remains. -/
theorem originalSelectedSignedIntegrable851
    (Q : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0 < β.re)
    (f : (ι → ℝ) → ℂ) (hf : Measurable f)
    (H : ℝ≥0∞) (hH : H ≠ ⊤)
    (hbound : (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q)) ≤ H) :
    Integrable (fun z => MagneticGrid.originalJoinedDensity944 Q β z * f z) := by
  constructor
  · apply Measurable.aestronglyMeasurable
    unfold MagneticGrid.originalJoinedDensity944
    have h := originalRealQuadraticMeas944 Q
    fun_prop
  · rw [hasFiniteIntegral_iff_norm, originalSelectedSignedL1_851 Q hQ β hβ f hf]
    exact lt_of_le_of_lt (mul_le_mul_right hbound _) (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH))

#print axioms originalSelectedSignedIntegrable851
#print axioms originalSelectedSignedComponentBound851
#print axioms originalSelectedSignedL1_851
end
end XuGap

/-! Original complete selected finite payload with actual full-incident
owner queries, genuine frozen-owner factors, selected optional ratio
labels, and actual distinct vector-tail event. The signed (12.9)
integral and complex Integrable follow from the literal product;
there is no independent henv or final signed L1 assumption. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators ENNReal Matrix
open Matrix MeasureTheory Finset Set XuGap
variable {X Seed Label L γ ι κ χ : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L]
  [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _

theorem originalActualFullIncidentComponentIntegrated851
    (sites : Seed→Finset X) (r : ℝ) (hr : 0≤r) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X)
    (hdiam : ∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (site : L→X) (frozenFactor : L→(ι→ℝ)→ℂ)
    (hfrozen : ∀ l∈frozen, ∃ s, site l∈originalFullSeedHalo851 sites r s)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ)
    (ownerPrice : originalFullSeedComponent851 sites r→ℝ)
    (F : γ→(ι→ℝ)→ℝ) (P : (ι→ℝ)→ℝ) (B₀ : ℝ)
    (howner0 : ∀ c,0≤ownerPrice c) (hF0 : ∀ g z,0≤F g z)
    (hB₀ : 0≤B₀)
    (howner : ∀ c z, ‖(∏ l ∈ originalFullMandatoryQueries851 sites r kind anchors c, mandatory l z) *
      (∏ l ∈ originalFullFrozenFor851 sites r frozen site c, frozenFactor l z)‖≤ownerPrice c)
    (hratio : ∀ g z,‖ratio g z‖≤F g z) (hbase : ∀ z,‖base z‖≤B₀)
    (hscore : ∀ z,‖score z‖≤P z)
    (e : κ×χ↪ι) (R : ℝ)
    (hrare : ∀ z, ¬ (∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2) → base z=0)
    (Q C : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0<β.re)
    {K D a S : ℝ} (hK : 0<K) (hC : (β.re • Q)*C=1)
    (hcap : (K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha : 0≤a) (has : 2*a≤1/(2*K))
    (d : γ→ι→ℝ) (x : γ→ℝ)
    (hd : ∀ g i,0≤d g i) (hx : ∀ g,0≤x g)
    (hD : ∀ g,∑ i,d g i≤D)
    (hsmall : ∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hmF : ∀ g,Measurable (F g))
    (hFbound : ∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k : ℕ) (hS : 0≤S) (hmP : Measurable P)
    (hP : ∀ z,0≤P z ∧ P z≤S*(1+∑ i,(z i)^2)^k)
    (hf : Measurable (originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score)) :
    let f:=originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score
    let B:=(∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c)*B₀
    let price:=ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) ≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
    Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z * f z) := by
  classical
  intro f B price
  have hB : 0≤B := mul_nonneg (Finset.prod_nonneg fun c _=>howner0 c) hB₀
  have he := originalFullSelectedActualPayloadEnvelope851 sites r hr kind anchors hdiam mandatory
    frozen site frozenFactor hfrozen ratio base score ownerPrice F P B₀ howner0 hF0
    (fun z=>(hP z).1) hB₀ howner hratio hbase hscore e R hrare
  have henv : ∀ z, ENNReal.ofReal ‖f z‖≤
      ENNReal.ofReal (B*(∏ g,F g z)*P z)*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z) := he
  have hReal : (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q)) ≤ price := by
    apply (lintegral_mono henv).trans
    exact originalSelectedGaussianComponent944 C (β.re • Q) hK
      (originalPositiveCovarianceScale944 hQ hβ) hC hcap ha has e d x F hd hx hD hsmall hF0 hmF
      hFbound k P (fun _=>B) hS hmP hP hB (fun _=>⟨hB,le_rfl⟩)
  have hfinite : price ≠ ⊤ := by
    unfold price
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_) ?_
    all_goals exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  constructor
  · rw [originalSelectedSignedL1_851 Q hQ β hβ f hf]
    exact mul_le_mul_right hReal _
  · exact originalSelectedSignedIntegrable851 Q hQ β hβ f hf price hfinite hReal

#print axioms originalActualFullIncidentComponentIntegrated851
end XuGap.NativeSchwartz
end


namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators ENNReal Matrix
open Matrix MeasureTheory Finset Set XuGap
variable {X Seed Label L γ ι κ χ SL SK : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L]
  [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
  [Fintype SL] [DecidableEq SL] [LT SK] {Path : SL → Type*} [∀ s,Fintype (Path s)]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _

/-- The actual selected integrated payload receives its base envelope
from the finite actual path-resolved valid matching sum. Complete true
per-path weights and signed numerical payload equality must be supplied
before clipping; no independent hbase or final integral assumption. -/
theorem originalActualFullIncidentMatchingIntegrated851
    (sites : Seed→Finset X) (r : ℝ) (hr : 0≤r) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X)
    (hdiam : ∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (site : L→X) (frozenFactor : L→(ι→ℝ)→ℂ)
    (hfrozen : ∀ l∈frozen, ∃ s, site l∈originalFullSeedHalo851 sites r s)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ)
    (ownerPrice : originalFullSeedComponent851 sites r→ℝ)
    (F : γ→(ι→ℝ)→ℝ) (P : (ι→ℝ)→ℝ) (B₀ : ℝ)
    (howner0 : ∀ c,0≤ownerPrice c) (hF0 : ∀ g z,0≤F g z)
    (hB₀ : 0≤B₀)
    (howner : ∀ c z, ‖(∏ l ∈ originalFullMandatoryQueries851 sites r kind anchors c, mandatory l z) *
      (∏ l ∈ originalFullFrozenFor851 sites r frozen site c, frozenFactor l z)‖≤ownerPrice c)
    (hratio : ∀ g z,‖ratio g z‖≤F g z)
    (key : SL ↪ SK)
    (dec : ∀ s, Path s → XuGap.MagneticGrid.ActualChoice851 SK)
    (w : (ι→ℝ) → (∀ s, Path s → ℝ))
    (u rmatch scalarCap : ℝ) (hu : 0<u)
    (hscalar0 : 0≤scalarCap)
    (hw : ∀ z s t,0≤w z s t)
    (hrow : ∀ z s,∑ t,w z s t*XuGap.MagneticGrid.actualPathAux851 u (dec s t)≤rmatch)
    (scalarFactor : (ι→ℝ)→ℂ)
    (piece : (ι→ℝ)→((∀ s,Path s)→ℂ))
    (hscalar : ∀ z,‖scalarFactor z‖≤scalarCap)
    (hpiece : ∀ z t,‖piece z t‖≤XuGap.MagneticGrid.actualValidPathBareWeight851
      key dec (w z) t)
    (hbaseExact : ∀ z, base z = scalarFactor z * (∑ t,piece z t))
    (hprice : scalarCap*rmatch^(Fintype.card SL)≤B₀)
    (hscore : ∀ z,‖score z‖≤P z)
    (e : κ×χ↪ι) (R : ℝ)
    (hrare : ∀ z, ¬ (∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2) → base z=0)
    (Q C : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0<β.re)
    {K D a S : ℝ} (hK : 0<K) (hC : (β.re • Q)*C=1)
    (hcap : (K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha : 0≤a) (has : 2*a≤1/(2*K))
    (d : γ→ι→ℝ) (x : γ→ℝ)
    (hd : ∀ g i,0≤d g i) (hx : ∀ g,0≤x g)
    (hD : ∀ g,∑ i,d g i≤D)
    (hsmall : ∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hmF : ∀ g,Measurable (F g))
    (hFbound : ∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k : ℕ) (hS : 0≤S) (hmP : Measurable P)
    (hP : ∀ z,0≤P z ∧ P z≤S*(1+∑ i,(z i)^2)^k)
    (hf : Measurable (originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score)) :
    let f:=originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score
    let B:=(∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c)*B₀
    let price:=ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) ≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
    Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z * f z) := by
  classical
  have hbase : ∀ z,‖base z‖≤B₀ := by
    intro z
    rw [hbaseExact z, norm_mul]
    have hsum : ‖∑ t,piece z t‖≤rmatch^(Fintype.card SL) :=
      XuGap.MagneticGrid.actualFullPathSignedPayloadBound851 key dec (w z) u rmatch hu
        (hw z) (hrow z) (piece z) (hpiece z)
    exact (mul_le_mul (hscalar z) hsum (norm_nonneg _) hscalar0).trans hprice
  exact originalActualFullIncidentComponentIntegrated851 sites r hr kind anchors hdiam mandatory
    frozen site frozenFactor hfrozen ratio base score ownerPrice F P B₀ howner0 hF0 hB₀
    howner hratio hbase hscore e R hrare Q C hQ β hβ hK hC hcap ha has d x hd hx hD hsmall
    hmF hFbound k hS hmP hP hf

#print axioms originalActualFullIncidentMatchingIntegrated851
end
end XuGap.NativeSchwartz
end

/-! Exact source body port: OriginalActualFullIncidentNativeMatchingIntegrated432 (see manifest). -/
section
/-! Direct native physical owner proof into the original full incident signed matching integration. No howner aggregate or hbase/final integral assumption. -/
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators ENNReal Matrix
open Matrix MeasureTheory Finset Set XuGap
variable {X Seed Label L γ ι κ χ SL SK : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L]
  [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
  [Fintype SL] [DecidableEq SL] [LT SK] {Path : SL → Type*} [∀ s,Fintype (Path s)]
variable {NF NB NC NK NA NH Fr De Li : Type} [Fintype NF][Fintype NB][Fintype NC][Fintype NK][Fintype NA][Fintype NH][DecidableEq NC]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _

/-- The actual selected integrated payload receives its base envelope
from the finite actual path-resolved valid matching sum. Complete true
per-path weights and signed numerical payload equality must be supplied
before clipping; no independent hbase or final integral assumption. -/
theorem originalActualFullIncidentNativeMatchingIntegrated432
    (sites : Seed→Finset X) (r : ℝ) (hr : 0≤r) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X)
    (hdiam : ∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (site : L→X) (frozenFactor : L→(ι→ℝ)→ℂ)
    (hfrozen : ∀ l∈frozen, ∃ s, site l∈originalFullSeedHalo851 sites r s)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ)
    (F : γ→(ι→ℝ)→ℝ) (P : (ι→ℝ)→ℝ) (B₀ : ℝ)
    (hF0 : ∀ g z,0≤F g z)
    (hB₀ : 0≤B₀)
    (hratio : ∀ g z,‖ratio g z‖≤F g z)
    (key : SL ↪ SK)
    (dec : ∀ s, Path s → XuGap.MagneticGrid.ActualChoice851 SK)
    (w : (ι→ℝ) → (∀ s, Path s → ℝ))
    (u rmatch scalarCap : ℝ) (hu : 0<u)
    (hscalar0 : 0≤scalarCap)
    (hw : ∀ z s t,0≤w z s t)
    (hrow : ∀ z s,∑ t,w z s t*XuGap.MagneticGrid.actualPathAux851 u (dec s t)≤rmatch)
    (scalarFactor : (ι→ℝ)→ℂ)
    (piece : (ι→ℝ)→((∀ s,Path s)→ℂ))
    (hscalar : ∀ z,‖scalarFactor z‖≤scalarCap)
    (hpiece : ∀ z t,‖piece z t‖≤XuGap.MagneticGrid.actualValidPathBareWeight851
      key dec (w z) t)
    (hbaseExact : ∀ z, base z = scalarFactor z * (∑ t,piece z t))
    (hprice : scalarCap*rmatch^(Fintype.card SL)≤B₀)
    (hscore : ∀ z,‖score z‖≤P z)
    (e : κ×χ↪ι) (R : ℝ)
    (hrare : ∀ z, ¬ (∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2) → base z=0)
    (Q C : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0<β.re)
    (seedC t : ℝ) (Nowner : originalFullSeedComponent851 sites r → ℕ)
    (hPhysical : ∀ c z, XuGap.ActualCompulsoryOwnerPhysicalData851.NativeOwnerData
      (Y:=X) (F:=NF) (B:=NB) (C:=NC) (K:=NK) (A:=NA) (H:=NH) (Fr:=Fr) (De:=De) (Li:=Li)
      (originalFullMandatoryQueries851 sites r kind anchors c)
      (originalFullFrozenFor851 sites r frozen site c)
      (fun l=>mandatory l z) (fun l=>frozenFactor l z) β seedC t (Nowner c))
    {K D a S : ℝ} (hK : 0<K) (hC : (β.re • Q)*C=1)
    (hcap : (K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha : 0≤a) (has : 2*a≤1/(2*K))
    (d : γ→ι→ℝ) (x : γ→ℝ)
    (hd : ∀ g i,0≤d g i) (hx : ∀ g,0≤x g)
    (hD : ∀ g,∑ i,d g i≤D)
    (hsmall : ∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hmF : ∀ g,Measurable (F g))
    (hFbound : ∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k : ℕ) (hS : 0≤S) (hmP : Measurable P)
    (hP : ∀ z,0≤P z ∧ P z≤S*(1+∑ i,(z i)^2)^k)
    (hf : Measurable (originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score)) :
    let f:=originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score
    let B:=(∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),Real.exp (-β.re*seedC*t^2*(Nowner c:ℝ)/2))*B₀
    let price:=ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) ≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
    Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z * f z) := by
  classical
  let ownerPrice : originalFullSeedComponent851 sites r → ℝ :=
    fun c=>Real.exp (-β.re*seedC*t^2*(Nowner c:ℝ)/2)
  have howner0 : ∀ c,0≤ownerPrice c := fun _=>Real.exp_nonneg _
  have howner : ∀ c z, ‖(∏ l ∈ originalFullMandatoryQueries851 sites r kind anchors c, mandatory l z) *
      (∏ l ∈ originalFullFrozenFor851 sites r frozen site c, frozenFactor l z)‖≤ownerPrice c :=
    fun c z=>XuGap.ActualCompulsoryOwnerPhysicalData851.NativeOwnerData.bound (hPhysical c z) hβ.le
  exact originalActualFullIncidentMatchingIntegrated851 sites r hr kind anchors hdiam mandatory
    frozen site frozenFactor hfrozen ratio base score ownerPrice F P B₀ howner0 hF0 hB₀
    howner hratio key dec w u rmatch scalarCap hu hscalar0 hw hrow scalarFactor piece
    hscalar hpiece hbaseExact hprice hscore e R hrare Q C hQ β hβ hK hC hcap ha has d x hd hx hD hsmall
    hmF hFbound k hS hmP hP hf

#print axioms originalActualFullIncidentNativeMatchingIntegrated432
end
end XuGap.NativeSchwartz
end
