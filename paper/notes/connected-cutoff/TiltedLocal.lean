import TiltedDifference
import BoostRegion
import LorentzPrimitive
import ChargeCurrentBound

/-! # Exact locality after changing spacelike cuts

The transformed profile minus the original one is a spacetime gradient
near the entire causal hull of the probe. Subtract that gradient using
the conservation equation, then apply graded locality term by term.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Paper.IsWightman
open Filter LineDeriv Matrix
open scoped Topology SchwartzMap
noncomputable section
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)

private theorem tilted_profiles (a : Space) (A : SpecialLinearGroup (Fin 2) ℂ)
    (g : Test) (hg : HasCompactSupport g) :
    ∀ᶠ R in atTop, ∃ f : Test, ∀ μ : Fin 4, ∀ x ∈ tsupport
      ((lorentz A⁻¹ 3 μ : ℂ) • poincareSmear a A (chargeSequence R) -
       (if μ = 3 then chargeSequence R else 0) -
       ∂_{EuclideanSpace.single μ (1:ℝ)} f : Test),
      ∀ u ∈ tsupport g, lorentzForm (x-u) (x-u) < 0 := by
  obtain ⟨M,hM⟩ := tilted_local_region A a (K:=tsupport g) hg
  filter_upwards [lorentz_charge_primitive a A M _ hM] with R hR
  obtain ⟨f,hf⟩ := hR
  refine ⟨f,fun μ x hx u hu => ?_⟩
  by_contra! ht
  apply (show x ∉ tsupport
      ((lorentz A⁻¹ 3 μ : ℂ) • poincareSmear a A (chargeSequence R) -
       (if μ = 3 then chargeSequence R else 0) -
       ∂_{EuclideanSpace.single μ (1:ℝ)} f : Test) from ?_) hx
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [hf μ x ⟨u,hu,ht⟩] with y hy
  rw [tilted_time_entry] at hy
  change (lorentz A⁻¹ 3 μ : ℂ) * poincareSmear a A (chargeSequence R) y -
      (if μ = 3 then chargeSequence R else (0:Test)) y -
      fderiv ℝ f y (EuclideanSpace.single μ 1) = 0
  rw [hy]
  split <;> exact sub_self _

theorem tilted_local (hw : IsWightman T)
    (a : Space) (A : SpecialLinearGroup (Fin 2) ℂ) (z y : ℂ) (β : Fin 2)
    (hd : ∀ (f : Test) (df : Fin 4 → Test),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ (Fin.castAdd 2 β) (df μ) = 0)
    (m : Field) (g : Test) (hg : HasCompactSupport g) :
    ∀ᶠ R in atTop, ∀ χ : T.domain, T.field m g (T.tiltedDifference a A z y β R χ) =
      chargeFieldSign m • T.tiltedDifference a A z y β R (T.field m g χ) := by
  filter_upwards [tilted_profiles a A g hg] with R hR
  obtain ⟨f,hf⟩ := hR
  let α := Fin.castAdd 2 β
  let df (μ : Fin 4) : Test := ∂_{EuclideanSpace.single μ (1:ℝ)} f
  let p := poincareSmear a A (chargeSequence R)
  let δ (μ : Fin 4) : Test := if μ = 3 then chargeSequence R else 0
  let d (μ : Fin 4) : Test := (lorentz A⁻¹ 3 μ : ℂ) • p - δ μ - df μ
  have he (χ : T.domain) : T.tiltedDifference a A z y β R χ =
      ∑ μ, T.supercurrent z y μ α (d μ) χ := by
    let J (μ : Fin 4) := hw.currentVacuumMap z y μ α χ
    have hδ : (∑ μ, J μ (δ μ)) = J 3 (chargeSequence R) := by
      rw [Finset.sum_eq_single 3]
      · simp [δ]
      · intro μ _ hμ
        simp [δ,hμ]
      · simp
    have hdf : (∑ μ, J μ (df μ)) = 0 := by
      have hs := hd f df (fun _ _ => rfl)
      simp only [J,currentVacuumMap_apply,← LinearMap.sum_apply]
      exact LinearMap.congr_fun hs χ
    have hw' : (∑ μ, T.supercurrent z y μ α (d μ) χ) = ∑ μ, J μ (d μ) := by
      simp only [J,currentVacuumMap_apply]
    rw [hw']
    simp only [d,map_sub,map_smul,Finset.sum_sub_distrib,hδ,hdf,sub_zero]
    simp only [J,currentVacuumMap_apply,QuantumTheory.tiltedDifference,QuantumTheory.currentReg,
      LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,α,p]
  have hs : chargeFieldSign m * chargeFieldSign m = 1 := by
    cases m <;> simp [chargeFieldSign,Field.fermionic]
  intro χ
  rw [he,he,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hw.supercurrent_local z y μ α (d μ) m g (hf μ),← mul_smul,hs,one_smul]

end
end Paper.IsWightman
