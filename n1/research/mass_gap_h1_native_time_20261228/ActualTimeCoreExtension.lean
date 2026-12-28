import XuGap.ActualSpectralPowerCore
import XuGap.ActualRapidFieldCompositePlateau
noncomputable section
namespace XuGap
open Filter Topology
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)

theorem actualTimeCore_extension (A D : ActualRapidBandMap T.resolution)
    (h : ∀ (n : ℕ) (x : T.resolution.smooth), T.cut n x = (x:H) →
      (actualEnergyGenerator T (A.linear T.resolution x):H) -
      A.value T.resolution (actualEnergyGenerator T x) = D.value T.resolution x) :
    gradedAction (actualN T) false (A.linear T.resolution) =
      D.linear T.resolution := by
  ext x
  have hg (y : T.resolution.smooth) :
      (gradedAction (actualN T) false (A.linear T.resolution) y:H) =
      (actualEnergyGenerator T (A.linear T.resolution y):H) -
        A.value T.resolution (actualEnergyGenerator T y) := by
    rw [gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply]
    change ((actualN T) (A.linear T.resolution y):H) -
      (A.linear T.resolution ((actualN T) y):H) = _
    unfold actualN
    simp only [LinearMap.add_apply,Module.End.one_apply,map_add,Submodule.coe_add]
    change (A.value T.resolution y + (actualEnergyGenerator T (A.linear T.resolution y):H))-
      (A.value T.resolution y + A.value T.resolution (actualEnergyGenerator T y)) = _
    abel
  rw [hg]
  change (actualEnergyBandMap T).value T.resolution (A.linear T.resolution x) -
    A.value T.resolution ((actualEnergyBandMap T).linear T.resolution x) = D.value T.resolution x
  have ha := (actualRapidBandMap_composite_plateau_tendsto T (actualEnergyBandMap T) A x).sub
    (actualRapidBandMap_composite_plateau_tendsto T A (actualEnergyBandMap T) x)
  have hd : Tendsto (fun n : ℕ => D.value T.resolution (actualEnergyPlateauSmooth T n x))
    atTop (𝓝 (D.value T.resolution x)) := by
    obtain ⟨C,hC,h⟩ := actualRapidBandMap_plateau_error T D x
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht : Tendsto (fun n : ℕ => C/(1+(n:ℝ))) atTop (𝓝 0) := by
      simpa [one_div,div_eq_mul_inv,add_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact h n) ht
  apply tendsto_nhds_unique (ha.congr' ?_) hd
  exact Eventually.of_forall fun n => by
    have hfix : T.cut (↑(n+1:ℕ)) (actualEnergyPlateauSmooth T n x) =
        (actualEnergyPlateauSmooth T n x:H) := by
      change T.cut (↑(n+1:ℕ)) (actualEnergyPlateau T n x) = actualEnergyPlateau T n x
      simpa only [Nat.cast_add,Nat.cast_one,ContinuousLinearMap.mul_apply] using
        DFunLike.congr_fun (actualEnergyPlateau_cut T n) (x:H)
    exact h (n+1) _ hfix

#print axioms XuGap.actualTimeCore_extension
end XuGap
