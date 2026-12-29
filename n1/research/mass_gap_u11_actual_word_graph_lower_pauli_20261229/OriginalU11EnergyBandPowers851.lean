import XuGap.ActualSpectralEnergyWeightedNorm
import XuGap.ActualSpectralPythagoras
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators InnerProductSpace
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T:JointSpectrum H)

def originalU11OnePlusEnergy851 : Module.End ℂ T.resolution.smooth :=
  1+actualEnergyGenerator T

theorem originalU11EnergyBandStep851 (x:T.resolution.smooth) (j:ℕ):
    (1+(j:ℝ))*‖T.resolution.band j x‖≤
      ‖T.resolution.band j (originalU11OnePlusEnergy851 T x)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  simpa [originalU11OnePlusEnergy851,LinearMap.add_apply] using
    actualEnergy_band_weighted_norm T x j

theorem originalU11EnergyBandPowers851 (x:T.resolution.smooth) (j m:ℕ):
    (1+(j:ℝ))^m*‖T.resolution.band j x‖≤
      ‖T.resolution.band j (((originalU11OnePlusEnergy851 T)^m) x)‖ := by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ,pow_succ',Module.End.mul_apply]
    calc
      _=(1+(j:ℝ))*((1+(j:ℝ))^m*‖T.resolution.band j x‖):=by ring
      _≤(1+(j:ℝ))*‖T.resolution.band j (((originalU11OnePlusEnergy851 T)^m) x)‖:=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _≤_:=originalU11EnergyBandStep851 T _ j

omit [CompleteSpace H] in
theorem originalU11BandNormLe851 (x:H) (j:ℕ):
    ‖T.resolution.band j x‖≤‖x‖ := by
  simpa using (T.resolution.band j).le_of_opNorm_le (T.resolution.contract j) x

theorem originalU11SeminormFromEnergy851 (x:T.resolution.smooth) (m:ℕ):
    T.resolution.pieces.p m x≤‖(((originalU11OnePlusEnergy851 T)^m) x:H)‖ := by
  apply T.resolution.pieces.least
  intro j
  exact (originalU11EnergyBandPowers851 T x j m).trans
    (originalU11BandNormLe851 T _ j)

#print axioms originalU11EnergyBandStep851
#print axioms originalU11EnergyBandPowers851
#print axioms originalU11BandNormLe851
#print axioms originalU11SeminormFromEnergy851
end
end XuGap.NativeSchwartz
