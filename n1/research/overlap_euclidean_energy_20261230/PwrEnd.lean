import PwrRational

/-!
# Strong continuity identifies all positive times from the rational ones
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal ComplexOrder
open OsReflection
namespace HeatPower
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ≥0 → H →L[ℂ] H}

theorem continuous_power (b : Heat P) :
    ContinuousOn (fun s : ℝ≥0 => cfc (heatPoint s) (P 1)) (Ioi 0) := by
  let f : Ioi (0 : ℝ≥0) → C(spectrum ℂ (P 1),ℂ) :=
    fun s => ⟨_,(power_cont s.val).continuousOn.restrict⟩
  have a : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : Ioi (0 : ℝ≥0) × spectrum ℂ (P 1) =>
      (↑(‖(x.2 : ℂ)‖ ^ (x.1.val : ℝ)) : ℂ))
    apply Complex.continuous_ofReal.comp
    apply Continuous.rpow
    · fun_prop
    · fun_prop
    · exact fun x => Or.inr (show 0 < (x.1.val : ℝ) from x.1.property)
  have h : IsStarNormal (P 1) := (time_sa b _).isStarNormal
  rw [continuousOn_iff_continuous_restrict]
  have eq : (Ioi (0 : ℝ≥0)).restrict (fun s => cfc (heatPoint s) (P 1)) =
      (cfcHom (R := ℂ) h) ∘ f := by
    funext s
    exact cfc_apply (heatPoint s.val) (P 1) h (power_cont _).continuousOn
  rw [eq]
  exact (cfcHom_continuous h).comp a

theorem power : PowerClaim := by
  intro H _ _ _ P b s hs
  ext v
  have h := (continuous_power b).continuousAt (isOpen_Ioi.mem_nhds hs)
  have a := (b.strong v).tendsto s |>.comp (times s)
  have c : Continuous (fun A : H →L[ℂ] H => A v) := by fun_prop
  have k := ((c.tendsto _).comp h.tendsto).comp (times s)
  refine tendsto_nhds_unique_of_eventuallyEq a k ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact congrArg (fun A : H →L[ℂ] H => A v) (rational b _ n hn)

#print axioms HeatPower.continuous_power
#print axioms HeatPower.power
end HeatPower
