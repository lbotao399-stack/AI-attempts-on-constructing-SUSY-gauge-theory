import Step05ActualNativePhysicalDescriptorCore432
import Step05ActualRawTopPhysicalCovariantLeafPrice432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]
local notation "V"=>RawTopPhysicalPotential432 n

theorem rawTopNativePhysicalCovCoeffUniform432(A:V)(D:ℝ)(hD:0≤D)
    (hA:∀e:Link n,‖rawTopPhysicalStoredMatrix432 A e‖≤D)
    (x:Site n)(p:List Step)(i j:Fin 4)(k:ℕ)(c:Fin 3):
    |rawTopPhysicalCovFaceCoeff432 A x p i j k c|≤
      ‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
        ((((2*p.length+4:ℕ):ℝ)*D)^k/(k.factorial:ℝ)):=by
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    rawTopPhysicalCovariantLeafPrice432 A x p i j k c D hD hA
def rawTopNativePhysicalJetColorCap432:ℝ:=∑c:Fin 3,‖colorBasis c‖

theorem rawTopNativePhysicalJetSubsetStoredBound432{k:ℕ}(q:Fin k→RawTopNativePhysicalJetSlot432 n)
    (S:Finset (Fin k))(e:Link n):
    ‖rawTopPhysicalStoredMatrix432 (fun l c=>∑j∈S,rawTopNativePhysicalJetBasis432 (q j) l c) e‖≤
      (k:ℝ)*rawTopNativePhysicalJetColorCap432:=by
  classical
  have hA(c:Fin 3):0≤∑j∈S,rawTopNativePhysicalJetBasis432 (q j) e c:=
    Finset.sum_nonneg (fun j _=>by unfold rawTopNativePhysicalJetBasis432;split <;> norm_num)
  have hB(c:Fin 3):(∑j∈S,rawTopNativePhysicalJetBasis432 (q j) e c)≤k:=by
    refine (Finset.sum_le_sum (fun j _=>show rawTopNativePhysicalJetBasis432 (q j) e c≤(1:ℝ) by
      unfold rawTopNativePhysicalJetBasis432;split <;> norm_num)).trans ?_
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (by simpa using Finset.card_le_univ S)
  unfold rawTopPhysicalStoredMatrix432 rawTopNativePhysicalJetColorCap432
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA c)]
  exact mul_le_mul_of_nonneg_right (hB c) (norm_nonneg _)

theorem rawTopNativePhysicalCovPolarUniform432{k:ℕ}(q:Fin k→RawTopNativePhysicalJetSlot432 n)
    (x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
      (fun t=>rawTopNativePhysicalJetBasis432 (q t))|≤
      (2:ℝ)^k/(k.factorial:ℝ)*
        (‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
          ((((2*p.length+4:ℕ):ℝ)*((k:ℝ)*rawTopNativePhysicalJetColorCap432))^k/(k.factorial:ℝ))) :=by
  classical
  let D:ℝ:=(k:ℝ)*rawTopNativePhysicalJetColorCap432
  let B:ℝ:=‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
          ((((2*p.length+4:ℕ):ℝ)*D)^k/(k.factorial:ℝ))
  have hD:0≤D:=mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))
  have hp(S:Finset (Fin k)):(|rawTopPhysicalCovFaceCoeff432 (fun l a=>∑t∈S,rawTopNativePhysicalJetBasis432 (q t) l a) x p i j k c|)≤B:=
    rawTopNativePhysicalCovCoeffUniform432 _ D hD (rawTopNativePhysicalJetSubsetStoredBound432 q S) x p i j k c
  unfold rawTopNativePhysicalPolarized432
  rw [abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤k.factorial)]
  apply (div_le_iff₀ (by positivity:(0:ℝ)<k.factorial)).mpr
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine (Finset.sum_le_sum (fun S _=>hp S)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_finset,Fintype.card_fin]
  unfold B D
  field_simp
  push_cast
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovPolarUniform432
