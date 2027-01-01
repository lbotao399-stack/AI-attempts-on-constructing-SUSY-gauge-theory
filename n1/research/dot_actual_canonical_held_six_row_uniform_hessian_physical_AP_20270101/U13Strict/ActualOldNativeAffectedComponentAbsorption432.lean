import ActualOldNativeSectorPartition432

/-! Original p118 absorption of the bounded affected-row cost by the
same actual very-large input energy. With canonical local sector
count, no global volume term appears. The genuine scale condition
24(2 floorρ+1)^4 t/T small is left explicit; actual physical row
uniform bounded residual still needs its own numerical proof. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem actualOldNativeAffectedCountAbsorptionScalar432
    (mF mN k:ℕ)(ρ t T C ε:ℝ)(ht:0≤t)(hT:0<T)(htT:t≤T)(hC:0≤C)(hε:0≤ε)
    (hCount:k≤24*(2*⌊ρ⌋₊+1)^4*mF+12*(2*⌊ρ⌋₊+1)^4*mN)
    (hSmall:24*C*((2*⌊ρ⌋₊+1:ℕ):ℝ)^4*(t/T)≤ε):
    C*t^2*(k:ℝ)≤ε*(t*T*(mF:ℝ)+T^2*(mN:ℝ)):=by
  let b:ℝ:=((2*⌊ρ⌋₊+1:ℕ):ℝ)^4
  have hb:0≤b:=by positivity
  have hcount:(k:ℝ)≤24*b*(mF:ℝ)+12*b*(mN:ℝ):=by dsimp [b];exact_mod_cast hCount
  have hmf:0≤(mF:ℝ):=by positivity
  have hmn:0≤(mN:ℝ):=by positivity
  have he:0≤t*T*(mF:ℝ)+T^2*(mN:ℝ):=by positivity
  have hScale:24*C*b*(t/T)≤ε:=hSmall
  have hNoise:C*t^2*(12*b*(mN:ℝ))≤24*C*b*(t/T)*(T^2*(mN:ℝ)):=by
    have h1:t^2≤2*t*T:=by nlinarith [mul_nonneg ht (sub_nonneg.mpr htT)]
    have h2:=mul_le_mul_of_nonneg_left h1 (show 0≤12*C*b*(mN:ℝ) by positivity)
    have heq:24*C*b*(t/T)*(T^2*(mN:ℝ))=24*C*b*t*T*(mN:ℝ):=by
      field_simp [hT.ne'] <;> ring
    rw [heq]
    nlinarith only [h2]
  have hFine:C*t^2*(24*b*(mF:ℝ))=24*C*b*(t/T)*(t*T*(mF:ℝ)):=by
    field_simp [hT.ne'] <;> ring
  calc
    _≤C*t^2*(24*b*(mF:ℝ)+12*b*(mN:ℝ)):=mul_le_mul_of_nonneg_left hcount (by positivity)
    _≤24*C*b*(t/T)*(t*T*(mF:ℝ)+T^2*(mN:ℝ)):=by
      rw [mul_add,mul_add,hFine]
      exact add_le_add_right hNoise _
    _≤_:=mul_le_mul_of_nonneg_right hScale he

variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
variable (F0:Finset (RegisteredFace N.val))(N0:Finset (RegisteredBond M.val))(T t:ℝ)
theorem actualOldNativeVeryLargeEnergyLower432(ht:0≤t)(hT:0≤T):
    t*T*((F0∩actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T).card:ℝ)+
      T^2*((N0∩actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T).card:ℝ)≤
    (∑p∈F0∩actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T,
      t*chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).fineGroup p))+
    ∑p∈N0∩actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T,
      chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).noiseGroup p)^2:=by
  classical
  apply add_le_add
  · calc
      _=(∑p∈F0∩actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T,t*T):=by simp [nsmul_eq_mul,mul_comm]
      _≤_:=Finset.sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_left ((Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2.le) ht)
  · calc
      _=(∑p∈N0∩actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T,T^2):=by simp [nsmul_eq_mul,mul_comm]
      _≤_:=Finset.sum_le_sum (fun p hp=>pow_le_pow_left₀ hT ((Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2.le) 2)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedCountAbsorptionScalar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeVeryLargeEnergyLower432
