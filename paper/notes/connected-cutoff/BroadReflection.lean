import BroadWindow
import NeutralSlope

/-! # A neutral-sector criterion for the broad reflection form

The mass comparison is made on the strip law. The reflection
inequality concerns the untilted physical expectation. Both
fixed physical period and increasing period are permitted.
-/
namespace Paper.Reflection
open Occupied Filter MeasureTheory
open scoped ComplexOrder Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 700000
variable {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (m : ∀ i, Fin (k i) → Field) (f : ∀ i, 𝓢(Fin (k i) → Space,ℂ))
    (hf : ∀ i, HasCompactSupport (f i))
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : SU2 → ℝ) (hw : IsCutoff w)
    (Z : ℕ → Matrix Field Field ℂ)
    (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0)) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ)
    (hp : ∀ i, ∀ y ∈ tsupport (f i), ∀ j, 0 < y j 3 ∧ y j 3 ≤ R)
    (hv : ∀ᶠ n in atTop, 2*R + δ ≤ ((N n).val:ℝ) * a n)
    (hN : ∀ᶠ n in atTop, Even (N n).val)
    (hZ : ∀ n u v, ¬ (u.fermionic ↔ v.fermionic) → Z n u v = 0)
    (p d q b : ℕ) {A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, ∀ u, ∑ v, ‖Z n u v‖ ≤ A * ((N n).val:ℝ)^p)
    (he : ∀ᶠ n in atTop,
      let μ := stripPath (weightLaw (wilsonFamily (N n) (β n) hw)) 1
      let t := (((N n).val:ℝ)^(d+3))⁻¹
      ∃ E : Set (GaugeField (N n*2)),
        (∀ᵐ U ∂μ.restrict E,
          lowCount (opposite (N n)) (fermionLinks U) ((N n).val^(2*d)) ≤ 1/2) ∧
        (((N n).val:ℝ)^q)⁻¹ * zeroSector (opposite (N n)) μ t ≤
          (∫ U in E, ‖gluinoIntegral (opposite (N n)) (fermionLinks U) t 0‖ ∂μ))
    (hc : ∀ᶠ n in atTop, ∀ r : Bool, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites (N n),
      ‖stripResponse (β n) hw (familyBlock m (fun i => ⇑(f i)) (a n) (Z n) r) x t‖ ≤
        C * Real.log ((N n).val:ℝ)^b / ((N n).val:ℝ)^4)

include hf ha hz hR hδ hp hv hN hZ hA hC hr he hc

theorem broad_neutral_sign :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ z : ℂ, 0 ≤ z ∧
      ‖z - expectation (β n) w
        (pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n))‖ < ε := by
  have hn := broad_side_grows N a ha hz hR hδ hv
  have ht : Tendsto (fun n => ((N n).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hl := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop ((d+(q+1)/2+18:ℕ):ℝ))
  refine family_sign m (fun i => ⇑(f i)) N hn a β w hw Z p (d+(q+1)/2+4) b
    hA hC ?_ ?_ (broad_weight f hf N a ha hz) hc
  · filter_upwards [hN,hn.eventually (eventually_ge_atTop 393372),hl,he] with n hn' hsize hlog h
    obtain ⟨E,hE,hμ⟩ := h
    exact strip_neutral_slope hn' (β n) hw hsize d q hlog E hE hμ
  · filter_upwards [hN,broad_window f N a ha hz hδ hp hv,hr] with n hn' hwin hrow
    exact ⟨hn',ha n,hwin,hZ n,hrow⟩

theorem broad_neutral_limit {y : ℂ}
    (ht : Tendsto (fun n => movingTensor (N:=N n) m f (a n) (β n) w (Z n)) atTop (𝓝 y))
    (hd : Tendsto (fun n => orientationDifference (N:=N n) m f (a n) (β n) w (Z n))
      atTop (𝓝 0)) : 0 ≤ y := by
  have hl := ht.add hd
  rw [add_zero] at hl
  refine complex_nonneg_of_approx ?_ (broad_neutral_sign m f hf N a β w hw Z ha hz
    hR hδ hp hv hN hZ p d q b hA hC hr he hc)
  refine hl.congr' ?_
  filter_upwards [hN,broad_window f N a ha hz hδ hp hv] with n hn hwin
  have h : expectation (β n) w (pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n)) -
      movingTensor (N:=N n) m f (a n) (β n) w (Z n) =
      orientationDifference (N:=N n) m f (a n) (β n) w (Z n) :=
    expectation_pairedFamily_difference (Z n) (hZ n) (β n) hw m (fun i => ⇑(f i))
      (a n) (ha n) hn hwin
  rw [← h,add_sub_cancel]

end
end Paper.Reflection
