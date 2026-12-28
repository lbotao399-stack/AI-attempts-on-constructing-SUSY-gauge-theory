import XuGap.ActualSpectralPlateauField
noncomputable section
open Filter Topology
open scoped InnerProductSpace BigOperators
namespace XuGap
section UniformGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (R : UnitResolution H) (A : ActualRapidBandMap R)
theorem actualRapidBandMap_rapid_bound (x : R.smooth) (p m : ℕ) (C B : ℝ)
    (hC : 0 ≤ C) (hB0 : 0 ≤ B)
    (hbound : ∀ (j k : ℕ) (v : H), (1+(j:ℝ))^p*‖R.band j (A.column k v)‖ ≤ C*(1+(k:ℝ))^m*‖v‖)
    (hB : ∀ k : ℕ, (1+(k:ℝ))^(m+2)*‖R.band k x‖ ≤ B)
    (j : ℕ) :
    (1+(j:ℝ))^p*‖R.band j (A.value R x)‖ ≤ 2*(C*B) := by
  have ht := ((R.band j).continuous.continuousAt.tendsto.comp (A.value_tendsto R x)).norm.const_mul ((1+(j:ℝ))^p)
  apply le_of_tendsto ht
  exact Eventually.of_forall fun n => by
    change (1+(j:ℝ))^p*‖R.band j (∑ k ∈ Finset.range n, A.column k (R.band k x))‖ ≤ _
    rw [map_sum]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum fun k _ => ?_).trans (band_series (mul_nonneg hC hB0) n)
    refine (hbound j k (R.band k x)).trans ?_
    have hk : 0 < (1+(k:ℝ))^2 := by positivity
    rw [mul_one_div,le_div_iff₀ hk]
    have h := mul_le_mul_of_nonneg_left (hB k) hC
    rw [pow_add] at h
    convert h using 1; ring


theorem actualRapidBandMap_norm_bound (x : R.smooth) (m : ℕ) (C B : ℝ) (hC : 0 ≤ C) (hB0 : 0 ≤ B)
    (ha : ∀ k, ‖A.column k‖ ≤ C*(1+(k:ℝ))^m)
    (hB : ∀ k : ℕ, (1+(k:ℝ))^(m+2)*‖R.band k x‖ ≤ B) :
    ‖A.value R x‖ ≤ 2*(C*B) := by
  apply le_of_tendsto (A.value_tendsto R x).norm
  exact Eventually.of_forall fun l => by
    refine (norm_sum_le _ _).trans ?_
    have hterm (k : ℕ) : ‖A.column k (R.band k x)‖ ≤ (C*B)*(1/(1+(k:ℝ))^2) := by
      refine ((A.column k).le_of_opNorm_le (ha k) (R.band k x)).trans ?_
      rw [mul_one_div,le_div_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left (hB k) hC
      rw [pow_add] at h
      convert h using 1; ring
    exact (Finset.sum_le_sum fun k _ => hterm k).trans (band_series (mul_nonneg hC hB0) l)
#print axioms XuGap.actualRapidBandMap_rapid_bound
#print axioms XuGap.actualRapidBandMap_norm_bound
end UniformGraph
section ActualCompositionGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (A B : ActualRapidBandMap T.resolution)
theorem actualRapidBandMap_composite_plateau_error (x : T.resolution.smooth) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖A.value T.resolution (B.linear T.resolution x)-
        A.value T.resolution (B.linear T.resolution (actualEnergyPlateauSmooth T n x))‖ ≤
          C/(1+(n:ℝ)) := by
  obtain ⟨C,m,hC,hA⟩ := A.size
  obtain ⟨D,k,hD,hB⟩ := B.rapid (m+2)
  obtain ⟨K,hK,herr⟩ := actualEnergyPlateau_rapid_error T x (k+2)
  refine ⟨4*C*D*K,by positivity,fun n => ?_⟩
  let y := x-actualEnergyPlateauSmooth T n x
  let z := B.linear T.resolution y
  have hz : ∀ j : ℕ, (1+(j:ℝ))^(m+2)*‖T.resolution.band j z‖ ≤ 2*(D*(K/(1+(n:ℝ)))) :=
    actualRapidBandMap_rapid_bound T.resolution B y (m+2) k D (K/(1+(n:ℝ)))
      hD (by positivity) hB (herr n)
  have h1 := actualRapidBandMap_norm_bound T.resolution A z m C _
    hC (by positivity) hA hz
  have heq : A.value T.resolution z =
      A.value T.resolution (B.linear T.resolution x)-
        A.value T.resolution (B.linear T.resolution (actualEnergyPlateauSmooth T n x)) := by
    unfold z y
    rw [map_sub]
    exact congrArg Subtype.val ((A.linear T.resolution).map_sub _ _)
  rw [← heq]
  convert h1 using 1; ring
#print axioms XuGap.actualRapidBandMap_composite_plateau_error
end ActualCompositionGraph


section CompositeExtension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (A B : ActualRapidBandMap T.resolution)

theorem actualRapidBandMap_composite_plateau_tendsto (x : T.resolution.smooth) :
    Tendsto (fun n : ℕ => A.value T.resolution (B.linear T.resolution
      (actualEnergyPlateauSmooth T n x))) atTop
      (𝓝 (A.value T.resolution (B.linear T.resolution x))) := by
  obtain ⟨C,hC,h⟩ := actualRapidBandMap_composite_plateau_error T A B x
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have ht : Tendsto (fun n : ℕ => C/(1+(n:ℝ))) atTop (𝓝 0) := by
    simpa [one_div,div_eq_mul_inv,add_comm] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
  rw [norm_sub_rev]
  exact h n

theorem actualRapidBandMap_locality_extension (c : ℂ)
    (h : ∀ (n : ℕ) (x : T.resolution.smooth), T.cut n x = (x:H) →
      A.value T.resolution (B.linear T.resolution x) =
        c • B.value T.resolution (A.linear T.resolution x)) :
    A.linear T.resolution * B.linear T.resolution =
      c • (B.linear T.resolution * A.linear T.resolution) := by
  ext x
  change A.value T.resolution (B.linear T.resolution x) =
    c • B.value T.resolution (A.linear T.resolution x)
  have hA := actualRapidBandMap_composite_plateau_tendsto T A B x
  have hB := (actualRapidBandMap_composite_plateau_tendsto T B A x).const_smul c
  apply tendsto_nhds_unique (hA.congr' ?_) hB
  exact Eventually.of_forall fun n => by
    have hfix : T.cut (↑(n+1:ℕ)) (actualEnergyPlateauSmooth T n x) =
        (actualEnergyPlateauSmooth T n x:H) := by
      change T.cut (↑(n+1:ℕ)) (actualEnergyPlateau T n x) = actualEnergyPlateau T n x
      simpa only [Nat.cast_add,Nat.cast_one,ContinuousLinearMap.mul_apply] using
        DFunLike.congr_fun (actualEnergyPlateau_cut T n) (x:H)
    exact h (n+1) _ hfix

#print axioms XuGap.actualRapidBandMap_composite_plateau_tendsto
#print axioms XuGap.actualRapidBandMap_locality_extension
end CompositeExtension



end XuGap
