import XuGap.ActualFiniteBandUltralimitSpectralSandwich
import XuGap.ActualRapidBandMap
import XuGap.SpectralEnergy
noncomputable section
open Filter Topology
open scoped InnerProductSpace BigOperators
namespace XuGap
section ActualPlateau
open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (T : JointSpectrum H)

def actualEnergyPlateau (n : ℕ) : H →L[ℂ] H := T.read (upperEnergyRamp n 0)

theorem actualEnergyPlateau_contract (n : ℕ) : ‖actualEnergyPlateau T n‖ ≤ 1 :=
  T.cost (upperEnergyRamp_bounded n 0) 1 (upperEnergyRamp_bounds n 0)

theorem actualEnergyPlateau_band_commute (n j : ℕ) :
    T.resolution.band j * actualEnergyPlateau T n =
      actualEnergyPlateau T n * T.resolution.band j := by
  change T.read (sliceSymbol j)*T.read (upperEnergyRamp n 0) =
    T.read (upperEnergyRamp n 0)*T.read (sliceSymbol j)
  rw [← T.mul (slice_bounded _) (upperEnergyRamp_bounded _ _),
    ← T.mul (upperEnergyRamp_bounded _ _) (slice_bounded _)]
  congr 1
  funext p
  exact mul_comm _ _

theorem actualEnergyPlateau_band_fixed (n j : ℕ) (h : j+1 ≤ n) :
    T.resolution.band j * actualEnergyPlateau T n = T.resolution.band j := by
  change T.read (sliceSymbol j)*T.read (upperEnergyRamp n 0) = T.read (sliceSymbol j)
  rw [← T.mul (slice_bounded _) (upperEnergyRamp_bounded _ _)]
  congr 1
  funext p
  by_cases hp : p.1 ≤ (j:ℝ)+1
  · rw [upperEnergyRamp_one _ _ _ (hp.trans (by exact_mod_cast h)),mul_one]
  · simp [sliceSymbol,hp]

theorem actualEnergyPlateau_cut (n : ℕ) :
    T.cut ((n:ℝ)+1)*actualEnergyPlateau T n = actualEnergyPlateau T n := by
  change T.read (energySymbol ((n:ℝ)+1))*T.read (upperEnergyRamp n 0) = _
  rw [← T.mul (energySymbol_bounded _) (upperEnergyRamp_bounded _ _)]
  congr 1
  funext p
  by_cases hp : p.1 ≤ (n:ℝ)+1
  · simp [energySymbol,hp]
  · rw [upperEnergyRamp_zero n 0 p (by simpa using le_of_not_ge hp),mul_zero]

def actualEnergyPlateauSmooth (n : ℕ) (x : T.resolution.smooth) : T.resolution.smooth :=
  ⟨actualEnergyPlateau T n x,by
    intro p
    obtain ⟨C,hC⟩ := x.property p
    refine ⟨C,fun j => ?_⟩
    rw [← ContinuousLinearMap.mul_apply,actualEnergyPlateau_band_commute T,
      ContinuousLinearMap.mul_apply]
    have hc : ‖actualEnergyPlateau T n (T.resolution.band j x)‖ ≤ ‖T.resolution.band j x‖ := by
      simpa using (actualEnergyPlateau T n).le_of_opNorm_le (actualEnergyPlateau_contract T n)
        (T.resolution.band j x)
    exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (1+(j:ℝ))^p)).trans (hC j)⟩

theorem actualEnergyPlateau_rapid_error (x : T.resolution.smooth) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n j : ℕ), (1+(j:ℝ))^p *
      ‖T.resolution.band j ((x-actualEnergyPlateauSmooth T n x:T.resolution.smooth):H)‖ ≤
      C/(1+(n:ℝ)) := by
  obtain ⟨B,hB⟩ := x.property (p+1)
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ (1+((0:ℕ):ℝ))^(p+1)*‖T.resolution.band 0 x‖).trans (hB 0)
  refine ⟨2*B,by positivity,fun n j => ?_⟩
  change (1+(j:ℝ))^p*‖T.resolution.band j ((x:H)-actualEnergyPlateau T n x)‖ ≤ _
  rw [map_sub]
  by_cases h : j+1 ≤ n
  · rw [← ContinuousLinearMap.mul_apply,actualEnergyPlateau_band_fixed T n j h,sub_self,norm_zero,mul_zero]
    positivity
  · have hj : n ≤ j := by omega
    rw [← ContinuousLinearMap.mul_apply,actualEnergyPlateau_band_commute T,ContinuousLinearMap.mul_apply]
    have hc := (actualEnergyPlateau T n).le_of_opNorm_le (actualEnergyPlateau_contract T n)
      (T.resolution.band j x)
    have hnorm : ‖T.resolution.band j x-actualEnergyPlateau T n (T.resolution.band j x)‖ ≤
        2*‖T.resolution.band j x‖ := (norm_sub_le _ _).trans (by linarith)
    refine (mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (1+(j:ℝ))^p)).trans ?_
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ (1+(j:ℝ))^p*(2*‖T.resolution.band j x‖)*(1+(j:ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [show (n:ℝ)≤j by exact_mod_cast hj]) (by positivity)
      _ = 2*((1+(j:ℝ))^(p+1)*‖T.resolution.band j x‖) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB j) (by norm_num)

#print axioms XuGap.actualEnergyPlateau_contract
#print axioms XuGap.actualEnergyPlateau_band_commute
#print axioms XuGap.actualEnergyPlateau_band_fixed
#print axioms XuGap.actualEnergyPlateau_cut
#print axioms XuGap.actualEnergyPlateau_rapid_error
end ActualPlateau
section ActualPlateauField
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (A : ActualRapidBandMap T.resolution)

theorem actualRapidBandMap_plateau_error (x : T.resolution.smooth) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖A.value T.resolution x-A.value T.resolution (actualEnergyPlateauSmooth T n x)‖ ≤ C/(1+(n:ℝ)) := by
  obtain ⟨C,m,hC,ha⟩ := A.size
  obtain ⟨B,hB,herr⟩ := actualEnergyPlateau_rapid_error T x (m+2)
  refine ⟨2*C*B,by positivity,fun n => ?_⟩
  let y := x-actualEnergyPlateauSmooth T n x
  have hsub : A.value T.resolution y =
      A.value T.resolution x-A.value T.resolution (actualEnergyPlateauSmooth T n x) :=
    congrArg Subtype.val ((A.linear T.resolution).map_sub x (actualEnergyPlateauSmooth T n x))
  rw [← hsub]
  apply le_of_tendsto (A.value_tendsto T.resolution y).norm
  exact Eventually.of_forall fun l => by
    refine (norm_sum_le _ _).trans ?_
    have hterm (k : ℕ) : ‖A.column k (T.resolution.band k y)‖ ≤
        (C*B/(1+(n:ℝ)))*(1/(1+(k:ℝ))^2) := by
      have h1 := (A.column k).le_of_opNorm_le (ha k) (T.resolution.band k y)
      refine h1.trans ?_
      have h2 := herr n k
      have hk : 0 < 1+(k:ℝ) := by positivity
      rw [show (C*B/(1+(n:ℝ)))*(1/(1+(k:ℝ))^2) =
          (C*B/(1+(n:ℝ)))/(1+(k:ℝ))^2 by ring]
      apply (le_div_iff₀ (pow_pos hk 2)).2
      have hh := mul_le_mul_of_nonneg_left h2 hC
      rw [pow_add] at hh
      convert hh using 1 <;> ring
    calc
      _ ≤ ∑ k ∈ Finset.range l,(C*B/(1+(n:ℝ)))*(1/(1+(k:ℝ))^2) :=
        Finset.sum_le_sum fun k _ => hterm k
      _ ≤ 2*(C*B/(1+(n:ℝ))) := band_series (by positivity) l
      _ = _ := by ring

#print axioms XuGap.actualRapidBandMap_plateau_error
end ActualPlateauField


end XuGap
