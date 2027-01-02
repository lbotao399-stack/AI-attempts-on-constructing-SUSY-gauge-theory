import BroadLimit
import BroadSeparated

/-! # Fixed separated correlations suffice for the broad reflection limit

The functional W is specified only through limits on compact tests off
the diagonals. In particular positivity is not among its hypotheses.
The remaining quantitative estimates belong to the lattice trajectory.
-/
namespace Paper.Reflection
open Occupied Filter MeasureTheory
open scoped ComplexOrder Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 1200000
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
    (hs : ∀ i, ∀ y ∈ tsupport (f i), Function.Injective y)
    (W : ∀ {l : ℕ}, (Fin l → Field) → ((Fin l → Space) → ℂ) → ℂ)
    (hW : ∀ {l : ℕ} (u : Fin l → Field) (φ : 𝓢(Fin l → Space,ℂ)),
      HasCompactSupport φ →
      (∀ y ∈ tsupport φ, Function.Injective y ∧ ∀ j, |y j 3| ≤ R+δ/4) →
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n) u φ)
        atTop (𝓝 (W u φ)))

include hf ha hz hR hδ hp hv hN hZ hA hC hr he hc hs hW

theorem broad_separated_nonneg
    (ho : Tendsto (fun n => orientationDifference (N:=N n) m f (a n) (β n) w (Z n))
      atTop (𝓝 0) ∨
      ((∀ᶠ n in atTop, ∀ i j u, star (Z n (m i j) u) * adjointFactor u =
        adjointFactor (m i j) * Z n (adjointLabel (m i j)) (adjointLabel u)) ∧
       (∀ᶠ n in atTop, ∀ i j u, Z n (m i j) u ≠ 0 → spatialLabel u))) :
    0 ≤ ∑ i, ∑ j, (∏ u, adjointFactor (m i u)) *
      W (pairedLabels (m i) (m j)) (pairedTest 0 (f i) (f j)) := by
  have hη : 0 < δ/4 := by positivity
  have hw' (i j : ι) (φ : 𝓢(Fin (k j+k i) → Space,ℂ))
      (hφ : tsupport φ ⊆ broadRegion (f i) (f j) (δ/4)) :
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n)
        (pairedLabels (m i) (m j)) φ) atTop (𝓝 (W (pairedLabels (m i) (m j)) φ)) := by
    refine hW _ φ ((broadRegion_compact _ _ (hf i) (hf j) _).of_isClosed_subset
      (isClosed_tsupport _) hφ) ?_
    intro y hy
    exact ⟨broadRegion_separated (hs i) (hs j) (fun x h l => (hp i x h l).1)
      (fun x h l => (hp j x h l).1) (hφ hy),broadRegion_time (hp i) (hp j) (hφ hy)⟩
  have hb (i j : ι) (φ : 𝓢(Fin (k j+k i) → Space,ℂ))
      (hφ : tsupport φ ⊆ broadRegion (f i) (f j) (δ/4)) :
      ∃ B : ℝ, ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n)
        (pairedLabels (m i) (m j)) φ‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hw' i j φ hφ).norm.bddAbove_range
    exact ⟨B,fun n => hB (Set.mem_range_self n)⟩
  let L := fun i j => W (pairedLabels (m i) (m j)) (pairedTest 0 (f i) (f j))
  have hL (i j : ι) : Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n)
      (pairedLabels (m i) (m j)) (pairedTest 0 (f i) (f j))) atTop (𝓝 (L i j)) := by
    have hK := broadRegion_compact _ _ (hf i) (hf j) (δ/4)
    have ht : tsupport (pairedTest 0 (f i) (f j)) ⊆ broadRegion (f i) (f j) (δ/4) :=
      closure_minimal (broadRegion_support _ _ ⟨le_rfl,hη.le⟩) hK.isClosed
    have hk : HasCompactSupport (pairedTest 0 (f i) (f j)) :=
      hK.of_isClosed_subset (isClosed_tsupport _) ht
    exact hw' i j (hk.toSchwartzMap (pairedTest_smooth _ _ _)) ht
  rcases ho with hd | ⟨h₁,h₂⟩
  · exact broad_fixed_nonneg m f hf N a β w hw Z ha hz hR hδ hp hv hN hZ p d q b
      hA hC hr he hc hη hb L hL hd
  · exact broad_spatial_nonneg m f hf N a β w hw Z ha hz hR hδ hp hv hN hZ p d q b
      hA hC hr he hc hη hb L hL h₁ h₂

end
end Paper.Reflection
