import Step05ActualNativeFineClassicalUnified432
import Step05ActualNativeFactorialConvolutionPrice432
import Step05ActualRawTopPhysicalCovariantFaceSeries432Rebound

/-! True original Wilson/covariant face Taylor coefficient price
uniform in N. Each path occurrence uses the original signed stored
matrix and factorial; the ordered convolution has polynomial
degree k in literal path length. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

theorem rawTopNativePhysicalExpCoeffBound432(B:Mat2)(D:ℝ)(hD:0≤D)(hB:‖B‖≤D)(k:ℕ):
    ‖rawTopPhysicalExpCoeff432 B k‖≤D^k/(k.factorial:ℝ):=by
  unfold rawTopPhysicalExpCoeff432
  rw [norm_smul,norm_inv,Complex.norm_natCast,div_eq_mul_inv,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (by positivity))
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hB _)

theorem rawTopNativePhysicalPathCoeffUniform432(A:V)(D:ℝ)(hD:0≤D)
    (hA:∀e:Link n,‖rawTopPhysicalStoredMatrix432 A e‖≤D)
    (x:Site n)(p:List Step)(k:ℕ):
    ‖rawTopPhysicalPathCoeff432 A x p k‖≤((p.length:ℝ)*D)^k/(k.factorial:ℝ):=by
  induction p generalizing x k with
  | nil=>
    by_cases hk:k=0
    · subst k;simp [rawTopPhysicalPathCoeff432,norm_one]
    · simp [rawTopPhysicalPathCoeff432,hk]
  | cons s p ih=>
    have hM:‖rawTopPhysicalSignedMatrix432 A x s‖≤D:=by
      cases s with
      | inl j=>exact hA (x,j)
      | inr j=>simpa [rawTopPhysicalSignedMatrix432,norm_neg] using hA (retreat x j,j)
    have hh:=rawTopNativeFactorialConvolutionNorm432
      (fun k=>rawTopPhysicalExpCoeff432 (rawTopPhysicalSignedMatrix432 A x s) k)
      (fun k=>rawTopPhysicalPathCoeff432 A (stepEnd x s) p k) 1 1 D ((p.length:ℝ)*D)
      (by norm_num) (by norm_num) hD (by positivity)
      (fun j=>by simpa using rawTopNativePhysicalExpCoeffBound432 _ D hD hM j)
      (fun j=>by simpa using ih (stepEnd x s) j) k
    change ‖∑a∈Finset.range (k+1),rawTopPhysicalExpCoeff432 (rawTopPhysicalSignedMatrix432 A x s) a*
        rawTopPhysicalPathCoeff432 A (stepEnd x s) p (k-a)‖≤_
    refine hh.trans_eq ?_
    simp only [one_mul,List.length_cons]
    congr 2
    push_cast
    ring

theorem rawTopNativePhysicalFaceLieCoeffUniform432(A:V)(D:ℝ)(hD:0≤D)
    (hA:∀e:Link n,‖rawTopPhysicalStoredMatrix432 A e‖≤D)
    (x:Site n)(i j:Fin 4)(k:ℕ):
    ‖rawTopPhysicalFaceLieCoeff432 A x i j k‖≤
      ‖rawTopLieProjectionCLM432‖*((4*D)^k/(k.factorial:ℝ)):=by
  rw [←rawTopPhysicalLieCoeffCLM432]
  exact (rawTopLieProjectionCLM432.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (by simpa [rawTopPhysicalFaceRoute432] using
      rawTopNativePhysicalPathCoeffUniform432 A D hD hA x (rawTopPhysicalFaceRoute432 i j) k) (norm_nonneg _))

theorem rawTopNativePhysicalCovCoeffUniform432(A:V)(D:ℝ)(hD:0≤D)
    (hA:∀e:Link n,‖rawTopPhysicalStoredMatrix432 A e‖≤D)
    (x:Site n)(p:List Step)(i j:Fin 4)(k:ℕ)(c:Fin 3):
    |rawTopPhysicalCovFaceCoeff432 A x p i j k c|≤
      ‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
        ((((2*p.length+4:ℕ):ℝ)*D)^k/(k.factorial:ℝ)):=by
  let W:=fun a=>rawTopPhysicalPathCoeff432 A x p a
  let L:=fun a=>rawTopPhysicalFaceLieCoeff432 A (endSigned x p) i j a
  let H:=fun a=>∑b∈Finset.range (a+1),L b*star (W (a-b))
  let r:ℝ:=(p.length:ℝ)*D
  let C:ℝ:=‖rawTopLieProjectionCLM432‖
  have hr:0≤r:=by unfold r;positivity
  have hC:0≤C:=by unfold C; exact norm_nonneg rawTopLieProjectionCLM432
  have hW(a:ℕ):‖W a‖≤1*(r^a/(a.factorial:ℝ)):=by
    simpa [W,r] using rawTopNativePhysicalPathCoeffUniform432 A D hD hA x p a
  have hL(a:ℕ):‖L a‖≤C*((4*D)^a/(a.factorial:ℝ)):=
    rawTopNativePhysicalFaceLieCoeffUniform432 A D hD hA _ i j a
  have hH(a:ℕ):‖H a‖≤C*((4*D+r)^a/(a.factorial:ℝ)):=by
    simpa [H,mul_one] using rawTopNativeFactorialConvolutionNorm432 L (fun t=>star (W t)) C 1 (4*D) r hC (by norm_num) (by positivity) hr hL
      (fun t=>by simpa using hW t) a
  have hp:=rawTopNativeFactorialConvolutionNorm432 W H 1 C r (4*D+r) (by norm_num) hC hr (by positivity) hW hH k
  have he:rawTopPhysicalCovFaceCoeff432 A x p i j k c=
      rawTopColorCoeffCLM432 c (∑a∈Finset.range (k+1),W a*H (k-a)):=by
    unfold rawTopPhysicalCovFaceCoeff432 W H L rawTopColorCoeffCLM432
    simp only [Finset.mul_sum,mul_assoc]
    rfl
  rw [he,←Real.norm_eq_abs]
  refine ((rawTopColorCoeffCLM432 c).le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (by
    simp only [one_mul]
    have he':r+(4*D+r)=((2*p.length+4:ℕ):ℝ)*D:=by unfold r;push_cast;ring
    rw [he']
    ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalPathCoeffUniform432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovCoeffUniform432
