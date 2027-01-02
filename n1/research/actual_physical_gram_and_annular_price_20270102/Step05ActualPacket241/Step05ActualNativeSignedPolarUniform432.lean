import Step05ActualNativeSignedPolarSupport432
import Step05ActualNativePhysicalJetUniformPrice432

/-! Actual signed physical numbered curvature polarization has
the same degree/path price as the unsigned leaf. Signed basis
read is 0 or ±1, so the actual subset sum stored color matrix costs
at most k times the fixed physical color basis cap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "V"=>RawTopPhysicalPotential432 N.val

theorem rawTopNativeSignedBasisReadAbs432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(q r:S):
    |rawTopOrdinarySignedPotential432 N cut center h (rawTopNativePhysicalJetBasis432 q) r.1 r.2|≤1:=by
  rw [rawTopNativeSignedBasisSlotRead432]
  split <;> split <;> norm_num

theorem rawTopNativeSignedSubsetStoredBound432{k:ℕ}(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(q:Fin k→S)(U:Finset (Fin k))(e:Link N.val):
    ‖rawTopPhysicalStoredMatrix432 (fun l c=>∑j∈U,
      rawTopOrdinarySignedPotential432 N cut center h (rawTopNativePhysicalJetBasis432 (q j)) l c) e‖≤
      (k:ℝ)*rawTopNativePhysicalJetColorCap432:=by
  classical
  have hB(c:Fin 3):|(∑j∈U,rawTopOrdinarySignedPotential432 N cut center h (rawTopNativePhysicalJetBasis432 (q j)) e c)|≤k:=by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    refine (Finset.sum_le_sum (fun t _=>rawTopNativeSignedBasisReadAbs432 N cut center h (q t) (e,c))).trans ?_
    simpa using (show (U.card:ℝ)≤k by exact_mod_cast (show U.card≤k by simpa using Finset.card_le_univ U))
  unfold rawTopPhysicalStoredMatrix432 rawTopNativePhysicalJetColorCap432
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB c) (norm_nonneg _)

theorem rawTopNativeSignedCovPolarUniform432{k:ℕ}(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(q:Fin k→S)(x:Site N.val)(p:List Step)(i j:Fin 4)(c:Fin 3):
    |rawTopNativeSignedCovPolar432 N cut center h x p i j c q|≤
      (2:ℝ)^k/(k.factorial:ℝ)*
        (‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
          ((((2*p.length+4:ℕ):ℝ)*((k:ℝ)*rawTopNativePhysicalJetColorCap432))^k/(k.factorial:ℝ))) :=by
  classical
  let D:ℝ:=(k:ℝ)*rawTopNativePhysicalJetColorCap432
  let B:ℝ:=‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
          ((((2*p.length+4:ℕ):ℝ)*D)^k/(k.factorial:ℝ))
  have hD:0≤D:=mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))
  have hp(U:Finset (Fin k)):(|rawTopPhysicalCovFaceCoeff432 (fun l a=>∑t∈U,
      rawTopOrdinarySignedPotential432 N cut center h (rawTopNativePhysicalJetBasis432 (q t)) l a) x p i j k c|)≤B:=
    rawTopNativePhysicalCovCoeffUniform432 _ D hD (rawTopNativeSignedSubsetStoredBound432 N cut center h q U) x p i j k c
  unfold rawTopNativeSignedCovPolar432 rawTopNativePhysicalPolarized432
  rw [abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤k.factorial)]
  apply (div_le_iff₀ (by positivity:(0:ℝ)<k.factorial)).mpr
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine (Finset.sum_le_sum (fun U _=>hp U)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_finset,Fintype.card_fin]
  unfold B D
  field_simp
  push_cast
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedSubsetStoredBound432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedCovPolarUniform432
