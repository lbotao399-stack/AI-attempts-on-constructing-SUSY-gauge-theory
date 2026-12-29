import XuGap.OriginalU11EnergyBandPowers851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
open scoped BigOperators
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T:JointSpectrum H)

theorem originalU11EnergyBandRead851 (x:T.resolution.smooth) (j:ℕ):
    T.resolution.band j (actualEnergyGenerator T x) =
      actualEnergyColumn T j (T.resolution.band j x) := by
  let A := actualEnergyBandMap T
  have h := (T.resolution.band j).continuous.continuousAt.tendsto.comp
    (A.value_tendsto T.resolution x)
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  change actualEnergyColumn T j (T.resolution.band j x) = T.resolution.band j (∑ k ∈ Finset.range n, actualEnergyColumn T k (T.resolution.band k x))
  symm
  rw [map_sum]
  rw [Finset.sum_eq_single j]
  · exact (actualEnergyColumn_band T j j _).trans (if_pos rfl)
  · intro k hk hne
    exact (actualEnergyColumn_band T j k _).trans (if_neg (Ne.symm hne))
  · exact fun h => False.elim (h (Finset.mem_range.mpr hn))

theorem originalU11EnergyGraphStep851 (x:T.resolution.smooth) (m:ℕ):
    T.resolution.pieces.p m (originalU11OnePlusEnergy851 T x) ≤
      2*T.resolution.pieces.p (m+1) x := by
  apply T.resolution.pieces.least
  intro j
  change (1+(j:ℝ))^m * ‖T.resolution.band j (originalU11OnePlusEnergy851 T x)‖ ≤ _
  rw [originalU11OnePlusEnergy851,LinearMap.add_apply,Module.End.one_apply,Submodule.coe_add,map_add,
    originalU11EnergyBandRead851 T]
  have h := (actualEnergyColumn T j).le_of_opNorm_le (actualEnergyColumn_cost T j) (T.resolution.band j x)
  have hp := T.resolution.pieces.dom (m+1) j x
  change (1+(j:ℝ))^(m+1)*‖T.resolution.band j x‖ ≤ _ at hp
  calc
    _ ≤ (1+(j:ℝ))^m*(‖T.resolution.band j x‖+‖actualEnergyColumn T j (T.resolution.band j x)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1+(j:ℝ))^m*(‖T.resolution.band j x‖+((j:ℝ)+1)*‖T.resolution.band j x‖) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (by simpa using h) _) (by positivity)
    _ ≤ 2*((1+(j:ℝ))^(m+1)*‖T.resolution.band j x‖) := by
      rw [pow_succ']; nlinarith [mul_nonneg (pow_nonneg (by positivity : 0≤1+(j:ℝ)) m)
        (mul_nonneg (by positivity : 0≤(j:ℝ)) (norm_nonneg (T.resolution.band j x)))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

theorem originalU11EnergyGraphPowers851 (x:T.resolution.smooth) (m n:ℕ):
    T.resolution.pieces.p m (((originalU11OnePlusEnergy851 T)^n) x) ≤
      2^n*T.resolution.pieces.p (m+n) x := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    calc
      _ ≤ 2*T.resolution.pieces.p (m+1) (((originalU11OnePlusEnergy851 T)^n) x) :=
        originalU11EnergyGraphStep851 T _ _
      _ ≤ 2*(2^n*T.resolution.pieces.p (m+1+n) x) :=
        mul_le_mul_of_nonneg_left (ih (m+1)) (by norm_num)
      _ = _ := by rw [pow_succ']; rw [show m+1+n=m+(n+1) by omega]; ring

theorem originalU11GraphFromSeminorm851 (x:T.resolution.smooth) (n:ℕ):
    ‖(((originalU11OnePlusEnergy851 T)^n) x:H)‖≤
      2^(n+1)*T.resolution.pieces.p (2+n) x := by
  calc
    _ ≤ 2*T.resolution.pieces.p 2 (((originalU11OnePlusEnergy851 T)^n) x) :=
      T.resolution.norm_bound _
    _ ≤ 2*(2^n*T.resolution.pieces.p (2+n) x) :=
      mul_le_mul_of_nonneg_left (originalU11EnergyGraphPowers851 T x 2 n) (by norm_num)
    _ = _ := by rw [pow_succ']; ring

#print axioms originalU11EnergyBandRead851
#print axioms originalU11EnergyGraphStep851
#print axioms originalU11EnergyGraphPowers851
#print axioms originalU11GraphFromSeminorm851
end
end XuGap.NativeSchwartz
