import XuGap.ActualSpectralEnergyWeightedNorm
import XuGap.ActualSpectralPythagoras
import XuGap.GraphScale
noncomputable section
open Filter Topology
namespace XuGap
section PowerCoreNative
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)

def actualN : Module.End ℂ T.resolution.smooth := 1+actualEnergyGenerator T

theorem actualEnergyCut : EnergyCut (actualEnergyGenerator T) T.cut :=
  T.energyCut _ (fun e _ x => actualEnergyGenerator_cut T e x)

def actualEnergyInvSymbol (p : FourMomentum) : ℂ := ((1+max p.1 0)⁻¹:ℝ)

theorem actualEnergyInvSymbol_bounded : BoundedSymbol actualEnergyInvSymbol := by
  refine ⟨Complex.continuous_ofReal.measurable.comp ?_,1,fun p => ?_⟩
  · exact (continuous_const.add (continuous_fst.max continuous_const)).measurable.inv
  · have h₀ : 0 ≤ (1+max p.1 0)⁻¹ := inv_nonneg.mpr (by positivity)
    rw [actualEnergyInvSymbol,Complex.norm_real,Real.norm_of_nonneg h₀]
    exact inv_le_one_of_one_le₀ (by linarith [le_max_right p.1 0])

/-- The inverse of 1+H on the actual smooth domain is the actual bounded spectral multiplier. -/
def actualEnergyInv (x : T.resolution.smooth) : T.resolution.smooth :=
  ⟨T.read actualEnergyInvSymbol x,by
    intro p
    obtain ⟨C,hC⟩ := x.property p
    refine ⟨C,fun j => ?_⟩
    have hcomm : T.resolution.band j * T.read actualEnergyInvSymbol =
        T.read actualEnergyInvSymbol * T.resolution.band j := by
      change T.read (sliceSymbol j)*T.read actualEnergyInvSymbol = T.read actualEnergyInvSymbol*T.read (sliceSymbol j)
      rw [← T.mul (slice_bounded j) actualEnergyInvSymbol_bounded,
        ← T.mul actualEnergyInvSymbol_bounded (slice_bounded j)]
      congr 1
      funext p
      exact mul_comm _ _
    change (1+(j:ℝ))^p*‖T.resolution.band j (T.read actualEnergyInvSymbol x)‖ ≤ C
    rw [← ContinuousLinearMap.mul_apply,hcomm,ContinuousLinearMap.mul_apply]
    have h1 : ‖T.read actualEnergyInvSymbol‖ ≤ 1 := T.cost actualEnergyInvSymbol_bounded 1 (fun p => by
      have h₀ : 0 ≤ (1+max p.1 0)⁻¹ := inv_nonneg.mpr (by positivity)
      rw [actualEnergyInvSymbol,Complex.norm_real,Real.norm_of_nonneg h₀]
      exact inv_le_one_of_one_le₀ (by linarith [le_max_right p.1 0]))
    exact (mul_le_mul_of_nonneg_left (by simpa using
      (T.read actualEnergyInvSymbol).le_of_opNorm_le h1 (T.resolution.band j x))
      (by positivity : 0 ≤ (1+(j:ℝ))^p)).trans (hC j)⟩

theorem actualN_inverse (x : T.resolution.smooth) : actualN T (actualEnergyInv T x) = x := by
  apply Subtype.ext
  let y := actualEnergyInv T x
  have heq (n : ℕ) : T.cut n (actualN T y) = T.cut n x := by
    change T.cut n ((y+actualEnergyGenerator T y:T.resolution.smooth):H) = _
    rw [Submodule.coe_add,map_add,actualEnergyGenerator_cut T]
    change T.read (energySymbol n) (T.read actualEnergyInvSymbol x) +
      T.read (fun p => (firstMoment n p:ℂ)) (T.read actualEnergyInvSymbol x) =
      T.read (energySymbol n) x
    rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
      ← T.mul (energySymbol_bounded _) actualEnergyInvSymbol_bounded,
      ← T.mul (firstMoment_bounded _) actualEnergyInvSymbol_bounded]
    let f := fun p => energySymbol n p*actualEnergyInvSymbol p
    let g := fun p => (firstMoment n p:ℂ)*actualEnergyInvSymbol p
    have hf := (energySymbol_bounded (n:ℝ)).product actualEnergyInvSymbol_bounded
    have hg := (firstMoment_bounded (n:ℝ)).product actualEnergyInvSymbol_bounded
    have hfg : (fun p => energySymbol n p-g p) = f := by
      funext p
      by_cases h : p.1 ≤ (n:ℝ)
      · simp only [energySymbol,firstMoment,h,if_true,actualEnergyInvSymbol,f,g]
        have hp : (1+max p.1 0) ≠ 0 := by positivity
        push_cast
        have hp' : (1+((max p.1 0:ℝ):ℂ)) ≠ 0 := by exact_mod_cast hp
        field_simp [hp']
      · simp [energySymbol,firstMoment,h,f,g]
    have hsub := T.sub (energySymbol_bounded (n:ℝ)) hg
    change T.read (fun p => energySymbol n p-g p) = _ at hsub
    rw [hfg] at hsub
    change T.read f x + T.read g x = _
    rw [hsub,ContinuousLinearMap.sub_apply,sub_add_cancel]
  exact tendsto_nhds_unique ((T.cut_tendsto (actualN T y)).congr' (Eventually.of_forall heq))
    (T.cut_tendsto x)

theorem actualN_symmetric (x y : T.resolution.smooth) :
    ⟪actualN T x,y⟫_ℂ = ⟪x,actualN T y⟫_ℂ := by
  have hhp (n : ℕ) : ⟪T.HP n x,(y:H)⟫_ℂ = ⟪(x:H),T.HP n y⟫_ℂ := by
    change ⟪T.read (fun p => (firstMoment n p:ℂ)) x,(y:H)⟫_ℂ = _
    have hs : (fun p => star (firstMoment n p:ℂ)) = fun p => (firstMoment n p:ℂ) :=
      funext fun p => Complex.conj_ofReal _
    rw [T.starLaw (firstMoment_bounded (n:ℝ)),hs]
    rfl
  have hH : ⟪(actualEnergyGenerator T x:H),(y:H)⟫_ℂ =
      ⟪(x:H),(actualEnergyGenerator T y:H)⟫_ℂ := by
    have h1 : Tendsto (fun n : ℕ => ⟪T.cut n (actualEnergyGenerator T x),(y:H)⟫_ℂ) atTop
        (𝓝 ⟪(actualEnergyGenerator T x:H),(y:H)⟫_ℂ) :=
      (T.cut_tendsto (actualEnergyGenerator T x)).inner tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => ⟪(x:H),T.cut n (actualEnergyGenerator T y)⟫_ℂ) atTop
        (𝓝 ⟪(x:H),(actualEnergyGenerator T y:H)⟫_ℂ) :=
      tendsto_const_nhds.inner (T.cut_tendsto (actualEnergyGenerator T y))
    apply tendsto_nhds_unique (h1.congr' ?_) h2
    exact Eventually.of_forall fun n => by
      change ⟪T.cut n (actualEnergyGenerator T x),(y:H)⟫_ℂ =
        ⟪(x:H),T.cut n (actualEnergyGenerator T y)⟫_ℂ
      rw [actualEnergyGenerator_cut T,actualEnergyGenerator_cut T]
      exact hhp n
  change ⟪(x:H)+(actualEnergyGenerator T x:H),(y:H)⟫_ℂ =
    ⟪(x:H),(y:H)+(actualEnergyGenerator T y:H)⟫_ℂ
  rw [inner_add_left,inner_add_right,hH]

theorem actualN_grows (x : T.resolution.smooth) : ‖x‖ ≤ ‖actualN T x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖(x:H)‖^2 ≤ ‖(actualN T x:H)‖^2
  have h := (T.resolution.exhaustive (x:H)).norm.pow 2
  apply le_of_tendsto h
  exact Eventually.of_forall fun n => by
    rw [actualSpectralBand_partial_norm T]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) (actualSpectralBand_partial_norm_le T (actualN T x) n)
    exact (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])).trans
      (actualEnergy_band_weighted_norm T x k)

theorem actualPowerCore : PowerCore (actualN T) where
  dense := T.resolution.dense
  onto := fun x => ⟨actualEnergyInv T x,actualN_inverse T x⟩
  symmetric := actualN_symmetric T
  grows := actualN_grows T

#print axioms XuGap.actualEnergyCut
#print axioms XuGap.actualEnergyInvSymbol_bounded
#print axioms XuGap.actualN_inverse
#print axioms XuGap.actualN_symmetric
#print axioms XuGap.actualN_grows
#print axioms XuGap.actualPowerCore
end PowerCoreNative


end XuGap
