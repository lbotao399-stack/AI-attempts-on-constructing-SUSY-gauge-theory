import BroadReflection
import BroadPair

/-! # The broad Gram matrix from fixed tensors on either period regime

For the spatial rows the orientation defect vanishes identically
on the sampling tail. For general rows that defect is explicit.
-/
namespace Paper.Reflection
open Occupied Filter MeasureTheory
open scoped ComplexOrder Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 800000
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
    {η : ℝ} (hη : 0 < η)
    (hb : ∀ i j, ∀ φ : 𝓢(Fin (k j+k i) → Space,ℂ),
      tsupport φ ⊆ broadRegion (f i) (f j) η →
      ∃ B : ℝ, ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n)
        (pairedLabels (m i) (m j)) φ‖ ≤ B)
    (L : ι → ι → ℂ)
    (hL : ∀ i j, Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n)
      (pairedLabels (m i) (m j)) (pairedTest 0 (f i) (f j))) atTop (𝓝 (L i j)))

include hf ha hz hη hb hL in
theorem broad_tensor_limit :
    Tendsto (fun n => movingTensor (N:=N n) m f (a n) (β n) w (Z n)) atTop
      (𝓝 (∑ i, ∑ j, (∏ u, adjointFactor (m i u)) * L i j)) := by
  unfold movingTensor
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have h := (broadPair_difference (f i) (f j) (hf i) (hf j) N a β w Z
    (pairedLabels (m i) (m j)) ha hz hη (hb i j)).add (hL i j)
  simp only [sub_add_cancel,zero_add] at h
  exact tendsto_const_nhds.mul h

include hf ha hz hR hδ hp hv hN hZ hA hC hr he hc hη hb hL

theorem broad_fixed_nonneg
    (hd : Tendsto (fun n => orientationDifference (N:=N n) m f (a n) (β n) w (Z n))
      atTop (𝓝 0)) :
    0 ≤ ∑ i, ∑ j, (∏ u, adjointFactor (m i u)) * L i j :=
  broad_neutral_limit m f hf N a β w hw Z ha hz hR hδ hp hv hN hZ p d q b hA hC hr he hc
    (broad_tensor_limit m f hf N a β w Z ha hz hη hb L hL) hd

theorem broad_spatial_nonneg
    (heq : ∀ᶠ n in atTop, ∀ i j u, star (Z n (m i j) u) * adjointFactor u =
      adjointFactor (m i j) * Z n (adjointLabel (m i j)) (adjointLabel u))
    (hs : ∀ᶠ n in atTop, ∀ i j u, Z n (m i j) u ≠ 0 → spatialLabel u) :
    0 ≤ ∑ i, ∑ j, (∏ u, adjointFactor (m i u)) * L i j := by
  refine complex_nonneg_of_approx ?_ (broad_neutral_sign m f hf N a β w hw Z ha hz
    hR hδ hp hv hN hZ p d q b hA hC hr he hc)
  refine (broad_tensor_limit m f hf N a β w Z ha hz hη hb L hL).congr' ?_
  filter_upwards [hN,broad_window f N a ha hz hδ hp hv,heq,hs] with n hn hwin h₁ h₂
  exact (expectation_pairedFamily_spatial (Z n) (hZ n) (β n) hw m (fun i => ⇑(f i))
    (a n) (ha n) hn hwin h₁ h₂).symm

end
end Paper.Reflection
