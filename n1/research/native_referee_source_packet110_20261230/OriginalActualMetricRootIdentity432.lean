import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The native sign binomial coefficient is also the inverse-square-root
coefficient of the actual flat stationary metric. This gives the finite
path cut of the SAME operator, with no weighted inverse assumed. -/
namespace OriginalActualMetricRootPath
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
open XuGap.ActualFiniteSU2OverlapU01

theorem signCoeff_range (n : ℕ) : 0 ≤ signCoeff n ∧ signCoeff n ≤ 1 := by
  induction n with
  | zero => norm_num [signCoeff]
  | succ n ih =>
    rw [signCoeff]
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hq : (0:ℝ) ≤ ((n:ℝ)+1/2)/((n:ℝ)+1) := by positivity
    have hr : ((n:ℝ)+1/2)/((n:ℝ)+1) ≤ 1 := by
      apply (div_le_one hp).2
      linarith
    exact ⟨mul_nonneg hq ih.1, (mul_le_mul_of_nonneg_left ih.2 hq).trans (by simpa using hr)⟩

variable {I : Type*} [Fintype I] [DecidableEq I]
theorem actualOpEntry (A: Matrix I I ℂ) (i j:I) : ‖A i j‖ ≤ ‖A‖ := by
  let v:EuclideanSpace ℂ I:=EuclideanSpace.single j 1
  have hv:‖v‖=1:=by simp [v,EuclideanSpace.single,PiLp.norm_single]
  have h:=A.l2_opNorm_mulVec v
  let w:EuclideanSpace ℂ I:=(EuclideanSpace.equiv I ℂ).symm (A *ᵥ v)
  have hw:‖w‖≤‖A‖:=by
    change ‖w‖≤_ at h
    simpa only [hv,mul_one] using h
  have hwi:w i=A i j:=by
    dsimp [w,v,EuclideanSpace.single]
    simp
  have hi:=PiLp.norm_apply_le w i
  rw [hwi] at hi
  exact hi.trans hw

theorem actualPower_difference [Nonempty I] (Q R : Matrix I I ℂ) (q:ℝ) (hq:0≤q)
    (hQ:‖Q‖≤q) (hR:‖R‖≤q) (n:ℕ) :
    ‖Q^(n+1)-R^(n+1)‖ ≤ (n+1:ℝ)*q^n*‖Q-R‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Q^(n+1+1)-R^(n+1+1)=
        (Q^(n+1)-R^(n+1))*Q + R^(n+1)*(Q-R) := by
      simp only [pow_succ]
      noncomm_ring
    rw [he]
    calc
      _ ≤ ‖(Q^(n+1)-R^(n+1))*Q‖+‖R^(n+1)*(Q-R)‖ := norm_add_le _ _
      _ ≤ ‖Q^(n+1)-R^(n+1)‖*‖Q‖ + ‖R^(n+1)‖*‖Q-R‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ((n+1:ℝ)*q^n*‖Q-R‖)*q + q^(n+1)*‖Q-R‖ := by
        apply add_le_add
        · exact mul_le_mul ih hQ (norm_nonneg _) (by positivity)
        · suffices h : ‖R^(n+1)‖ ≤ q^(n+1) from
            mul_le_mul_of_nonneg_right h (norm_nonneg _)
          exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hR _)
      _ = _ := by push_cast; rw [pow_succ]; ring

theorem actualRange_powers (d:I→I→ℝ) (r:ℝ) (_hr:0≤r)
    (hzero:∀ i,d i i=0) (htri:∀ i j k,d i j≤d i k+d k j)
    (Q: Matrix I I ℂ) (hQ:∀ i j,r<d i j→Q i j=0)
    (n:ℕ) (i j:I) (h:(n:ℝ)*r<d i j) : (Q^n) i j=0 := by
  induction n generalizing i j with
  | zero =>
    have hij:i≠j := by intro e; subst j; simp [hzero] at h
    simp [hij]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk:r<d k j
    · rw [hQ k j hk,mul_zero]
    · have hn:(n:ℝ)*r<d i k := by
        have ht:=htri i j k
        push_cast at h
        nlinarith only [h,ht, le_of_not_gt hk]
      rw [ih i k hn,zero_mul]

def rootPolynomial (Q: Matrix I I ℂ) (k:ℕ) : Matrix I I ℂ :=
  ∑ n ∈ Finset.range (k+1), (signCoeff n : ℂ) • Q^n

theorem actualRootPolynomial_range (d:I→I→ℝ) (r:ℝ) (hr:0≤r)
    (hzero:∀ i,d i i=0) (htri:∀ i j k,d i j≤d i k+d k j)
    (Q: Matrix I I ℂ) (hQ:∀ i j,r<d i j→Q i j=0)
    (k:ℕ) (i j:I) (h:(k:ℝ)*r<d i j) : rootPolynomial Q k i j=0 := by
  unfold rootPolynomial
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro n hn
  have hn':(n:ℝ)≤k := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hd := (mul_le_mul_of_nonneg_right hn' hr).trans_lt h
  simp only [Matrix.smul_apply,smul_eq_mul, actualRange_powers d r hr hzero htri Q hQ n i j hd, mul_zero]

def rootTerm (Q : Matrix I I ℂ) (n:ℕ) : Matrix I I ℂ :=
  (signCoeff n : ℂ) • Q^n

def rootSeries (Q : Matrix I I ℂ) : Matrix I I ℂ := ∑' n, rootTerm Q n

theorem norm_rootTerm [Nonempty I] (Q: Matrix I I ℂ) (q:ℝ)
    (_hq:0≤q)(hQ:‖Q‖≤q)(n:ℕ) : ‖rootTerm Q n‖≤q^n := by
  rw [rootTerm,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_range n).1]
  calc
    _ ≤ 1*‖Q^n‖ := mul_le_mul_of_nonneg_right (signCoeff_range n).2 (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hQ _)

theorem rootSeries_summable [Nonempty I] (Q: Matrix I I ℂ) (q:ℝ)
    (hq:0≤q)(hq1:q<1)(hQ:‖Q‖≤q) : Summable (rootTerm Q) :=
  (hasSum_geometric_of_lt_one hq hq1).summable.of_norm_bounded (norm_rootTerm Q q hq hQ)

theorem rootSeries_tail [Nonempty I] (Q: Matrix I I ℂ) (q:ℝ)
    (hq:0≤q)(hq1:q<1)(hQ:‖Q‖≤q)(k:ℕ) :
    ‖rootSeries Q-rootPolynomial Q k‖≤q^(k+1)/(1-q) := by
  have hs:=rootSeries_summable Q q hq hq1 hQ
  have hsum:=hs.sum_add_tsum_nat_add (k+1)
  change rootPolynomial Q k + (∑' n, rootTerm Q (n+(k+1))) = rootSeries Q at hsum
  rw [←hsum,add_sub_cancel_left]
  have hg : HasSum (fun n:ℕ => q^(n+(k+1))) (q^(k+1)/(1-q)) := by
    simpa only [pow_add,div_eq_mul_inv,mul_comm] using
      (hasSum_geometric_of_lt_one hq hq1).mul_left (q^(k+1))
  exact tsum_of_norm_bounded hg (fun n=>norm_rootTerm Q q hq hQ (n+(k+1)))

theorem rootSeries_difference [Nonempty I] (Q R : Matrix I I ℂ) (q:ℝ)
    (hq:0≤q)(hq1:q<1)(hQ:‖Q‖≤q)(hR:‖R‖≤q) :
    ‖rootSeries Q-rootSeries R‖≤‖Q-R‖/(1-q)^2 := by
  have sQ:=rootSeries_summable Q q hq hq1 hQ
  have sR:=rootSeries_summable R q hq hq1 hR
  unfold rootSeries
  rw [←sQ.tsum_sub sR]
  have hs:=sQ.sub sR
  rw [←hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,rootTerm,pow_zero,sub_self,zero_add]
  have hqnorm:‖q‖<1:=by rwa [Real.norm_of_nonneg hq]
  have hg : HasSum (fun n:ℕ => (n+1:ℝ)*q^n*‖Q-R‖) (‖Q-R‖/(1-q)^2) := by
    have h0 : HasSum (fun n:ℕ => (n+1:ℝ)*q^n) (1/(1-q)^2) := by
      simpa only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one] using
        (hasSum_choose_mul_geometric_of_norm_lt_one 1 hqnorm)
    have h1 := h0.mul_right ‖Q-R‖
    rw [show ‖Q-R‖/(1-q)^2=(1/(1-q)^2)*‖Q-R‖ by ring]
    exact h1
  apply tsum_of_norm_bounded hg
  intro n
  rw [←smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_range _).1]
  calc
    _ ≤ 1*‖Q^(n+1)-R^(n+1)‖ :=
      mul_le_mul_of_nonneg_right (signCoeff_range _).2 (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact actualPower_difference Q R q hq hQ hR n

theorem actualRootSeries_path_bound [Nonempty I]
    (d:I→I→ℝ) (r:ℝ) (hr:0≤r)
    (hzero:∀ i,d i i=0) (htri:∀ i j k,d i j≤d i k+d k j)
    (Q R: Matrix I I ℂ) (q:ℝ) (hq:0≤q)(hq1:q<1)
    (hQ:‖Q‖≤q)(hR:‖R‖≤q)(hpath:∀ i j,r<d i j→R i j=0)
    (k:ℕ)(i j:I)(h:(k:ℝ)*r<d i j) :
    ‖rootSeries Q i j‖ ≤ ‖Q-R‖/(1-q)^2+q^(k+1)/(1-q) := by
  have hz:=actualRootPolynomial_range d r hr hzero htri R hpath k i j h
  have e1:=actualOpEntry (rootSeries Q-rootSeries R) i j
  have e2:=actualOpEntry (rootSeries R-rootPolynomial R k) i j
  rw [Matrix.sub_apply,hz,sub_zero] at e2
  rw [Matrix.sub_apply] at e1
  calc
    _ = ‖(rootSeries Q i j-rootSeries R i j)+rootSeries R i j‖ := by rw [sub_add_cancel]
    _ ≤ ‖rootSeries Q i j-rootSeries R i j‖ + ‖rootSeries R i j‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (e1.trans (rootSeries_difference Q R q hq hq1 hQ hR))
      (e2.trans (rootSeries_tail R q hq hq1 hR k))

end
end OriginalActualMetricRootPath

namespace OriginalActualNativeRootCoefficient
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section

def b (n:ℕ):ℝ := ∑ k∈Finset.range (n+1),signCoeff k*signCoeff (n-k)
def w (n:ℕ):ℝ := ∑ k∈Finset.range (n+1),(k:ℝ)*(signCoeff k*signCoeff (n-k))

theorem actual_weighted_reflect (n:ℕ): 2*w n=(n:ℝ)*b n := by
  unfold w b
  rw [two_mul]
  nth_rw 2 [←Finset.sum_range_reflect (fun k:ℕ=>(k:ℝ)*(signCoeff k*signCoeff (n-k))) (n+1)]
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn:k≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hkn,Nat.cast_sub hkn]
  ring

theorem actual_weighted_successor (n:ℕ): w (n+1)=w n+(1/2:ℝ)*b n := by
  unfold w b
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Nat.succ_sub_succ_eq_sub,Nat.cast_add,Nat.cast_one,signCoeff]
  have h:(k:ℝ)+1≠0:=by positivity
  field_simp

theorem actual_conv_successor (n:ℕ): b (n+1)=b n := by
  have h0:=actual_weighted_reflect n
  have h1:=actual_weighted_reflect (n+1)
  have h2:=actual_weighted_successor n
  push_cast at h1
  have hz:(n:ℝ)+1≠0:=by positivity
  apply mul_left_cancel₀ hz
  nlinarith only [h0,h1,h2]

theorem actual_conv_one (n:ℕ): b n=1 := by
  induction n with
  | zero => simp [b,signCoeff]
  | succ n ih => rw [actual_conv_successor,ih]

end
end OriginalActualNativeRootCoefficient

namespace OriginalActualMetricRootIdentity
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra Topology
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualMetricRootPath OriginalActualNativeRootCoefficient
noncomputable section
variable {I: Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem actualSeries_Cauchy_term (Q:Matrix I I ℂ) (n:ℕ):
    (∑ k ∈ Finset.range (n+1), rootTerm Q k * rootTerm Q (n-k))=Q^n := by
  calc
    _ = ∑ k ∈ Finset.range (n+1), ((signCoeff k*signCoeff (n-k):ℝ):ℂ) • Q^n := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn:k≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [rootTerm,smul_mul_assoc,mul_smul_comm,smul_smul,←pow_add,
        Nat.add_sub_of_le hkn,Complex.ofReal_mul]
      rw [mul_comm]
    _ = _ := by
      rw [←Finset.sum_smul,←Complex.ofReal_sum]
      change ((b n:ℝ):ℂ) • Q^n = Q^n
      simp [actual_conv_one]

theorem actualSeries_sq (Q:Matrix I I ℂ) (q:ℝ)(hq:0≤q)(hq1:q<1)(hQ:‖Q‖≤q):
    rootSeries Q * rootSeries Q=Ring.inverse (1-Q) := by
  have hs:Summable (fun n=>‖rootTerm Q n‖) :=
    (hasSum_geometric_of_lt_one hq hq1).summable.of_norm_bounded
      (fun n=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
        norm_rootTerm Q q hq hQ n)
  unfold rootSeries
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs hs]
  simp_rw [actualSeries_Cauchy_term]
  exact geom_series_eq_inverse Q (hQ.trans_lt hq1)

theorem actualSeries_nonneg (Q:Matrix I I ℂ) (q:ℝ)(hq:0≤q)(hq1:q<1)
    (hNorm:‖Q‖≤q)(hQ:Q.PosSemidef) : 0≤rootSeries Q := by
  have ht : Filter.Tendsto (fun s:Finset ℕ => ∑ n ∈ s, rootTerm Q n) Filter.atTop
      (𝓝 (rootSeries Q)) := (rootSeries_summable Q q hq hq1 hNorm).hasSum
  have hp (s:Finset ℕ) : (∑ n ∈ s, rootTerm Q n).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    apply Finset.sum_nonneg
    intro n _
    rw [Matrix.nonneg_iff_posSemidef]
    unfold rootTerm
    exact (hQ.pow n).smul (by exact_mod_cast (signCoeff_range n).1)
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have hclosed : IsClosed {M : Matrix I I ℂ | star M = M} :=
      isClosed_eq continuous_star continuous_id
    exact hclosed.mem_of_tendsto ht (Filter.Eventually.of_forall
      (fun s => (hp s).isHermitian))
  · intro x
    let f : Matrix I I ℂ → ℂ := fun M=>star x ⬝ᵥ (M *ᵥ x)
    have hcont : Continuous f := continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const)
    have hx : IsClosed {z:ℂ | 0≤z} := by
      have he : {z:ℂ | 0≤z} = {z:ℂ | 0≤z.re} ∩ {z:ℂ | (0:ℝ)=z.im} := by
        ext z; simp [Complex.nonneg_iff]
      rw [he]
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq continuous_const Complex.continuous_im)
    exact hx.mem_of_tendsto (hcont.continuousAt.tendsto.comp ht)
      (Filter.Eventually.of_forall (fun s=>(hp s).dotProduct_mulVec_nonneg x))

theorem actualSeries_positive_inverseRoot (Q:Matrix I I ℂ) (q:ℝ)
    (hq:0≤q)(hq1:q<1)(hQ:‖Q‖≤q)(hp:Q.PosSemidef):
    rootSeries Q=CFC.sqrt (Ring.inverse (1-Q)) :=
  (CFC.sqrt_unique (actualSeries_sq Q q hq hq1 hQ) (actualSeries_nonneg Q q hq hq1 hQ hp)).symm

omit [Nonempty I] in
theorem actualSeries_commute (Q:Matrix I I ℂ) : Commute (rootSeries Q) Q := by
  unfold rootSeries
  apply Commute.tsum_left
  intro n
  unfold rootTerm
  exact ((Commute.refl Q).pow_left n).smul_left _

theorem actualSeries_normalizes (Q:Matrix I I ℂ) (q:ℝ)
    (hq:0≤q)(hq1:q<1)(hQ:‖Q‖≤q) :
    rootSeries Q*(1-Q)*rootSeries Q=1 := by
  have hc:rootSeries Q*(1-Q)=(1-Q)*rootSeries Q := by
    rw [mul_sub,sub_mul,mul_one,one_mul,(actualSeries_commute Q).eq]
  calc
    _ = (rootSeries Q*rootSeries Q)*(1-Q) := by
      rw [mul_assoc,←hc,←mul_assoc]
    _ = Ring.inverse (1-Q)*(1-Q) := by rw [actualSeries_sq Q q hq hq1 hQ]
    _ = 1 := by
      rw [←geom_series_eq_inverse Q (hQ.trans_lt hq1)]
      exact geom_series_mul_neg Q (hQ.trans_lt hq1)

end
end OriginalActualMetricRootIdentity
#print axioms OriginalActualMetricRootIdentity.actualSeries_Cauchy_term
#print axioms OriginalActualMetricRootIdentity.actualSeries_sq
#print axioms OriginalActualMetricRootIdentity.actualSeries_nonneg
#print axioms OriginalActualMetricRootIdentity.actualSeries_positive_inverseRoot
#print axioms OriginalActualMetricRootIdentity.actualSeries_commute
#print axioms OriginalActualMetricRootIdentity.actualSeries_normalizes
