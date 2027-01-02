import FieldSchwinger
import FamilyCompact
import SigmaGrowth
import SigmaLaw

/-! # From two estimates on the Wilson interpolation to the ordered reflection form

The finite conclusion uses neither convergence nor an orientation
intertwiner. The subsequent Schwinger statement keeps the separate
orientation defect and the fixed-test convergence visible.
-/
namespace Paper.Reflection
open Occupied Filter MeasureTheory
open scoped ComplexOrder SchwartzMap Topology
noncomputable section

variable {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (m : ∀ i, Fin (k i) → Field) (f : ∀ i, 𝓢(Fin (k i) → Space,ℂ))
    (hf : ∀ i, TimeOrdered (f i)) (N : ℕ → ℕ+) (a β : ℕ → ℝ)
    (w : SU2 → ℝ) (hw : IsCutoff w) (Z : ℕ → Matrix Field Field ℂ)
    (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    (hN : ∀ᶠ n in atTop, Even (N n).val)
    (hZ : ∀ n u v, ¬ (u.fermionic ↔ v.fermionic) → Z n u v = 0)
    (pr b d q : ℕ) {R B C : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, ∀ u, ∑ v, ‖Z n u v‖ ≤ R * ((N n).val:ℝ)^pr)
    (hi : ∀ᶠ n in atTop, ∀ᵐ U ∂weightLaw (wilsonFamily (N n) (β n) hw),
      ∃ z : ℤ, latticeIndex (opposite (N n)) (fermionLinks U) = 4*z)
    (hm : ∀ᶠ n in atTop, ∀ j ≤ 6*(N n).val^4, Even j →
      ‖sigmaMoment (opposite (N n)) (stripPath (weightLaw (wilsonFamily (N n) (β n) hw)) 1) j‖ ≤
        (j.factorial:ℝ) * (B * ((N n).val:ℝ)^(d+b*j)))
    (hc : ∀ᶠ n in atTop, ∀ r : Bool, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites (N n),
      ‖stripResponse (β n) hw (familyBlock m (fun i => ⇑(f i)) (a n) (Z n) r) x t‖ ≤
        C * Real.log ((N n).val:ℝ)^q / ((N n).val:ℝ)^4)

include hf ha hz hN hZ hR hB hC hr hi hm hc

theorem family_axial_sign
    (hn : Tendsto (fun n => (N n).val) atTop atTop)
    (hp : ∀ᶠ n in atTop, ∀ i, positiveWindow (N n) (a n) (f i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ z : ℂ, 0 ≤ z ∧
      ‖z - expectation (β n) w
        (pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n))‖ < ε := by
  let W := fun n => wilsonFamily (N n) (β n) hw
  let μ := fun n => stripPath (weightLaw (W n)) 1
  have h0 (n : ℕ) : 0 < massPartition (opposite (N n)) (μ n) 0 :=
    stripPath_positive _ (weightLaw_regular (W n)) (weightLaw_vacuum _ (opposite (N n))) 1
  have hi' : ∀ᶠ n in atTop, ∀ᵐ U ∂μ n, Regular (fermionLinks U) ∧ ∃ z : ℤ,
      latticeIndex (opposite (N n)) (fermionLinks U) = 4*z := by
    filter_upwards [hi] with n h
    exact (stripPath_ae _ 1 _).mpr ((weightLaw_regular (W n)).and h)
  obtain ⟨l,hl⟩ := (sigmaMoment_slope_iff N hn (fun n => opposite (N n)) μ hi'
    (Eventually.of_forall h0)).2 ⟨b,d,B,hB,hm⟩
  refine family_sign m (fun i => ⇑(f i)) N hn a β w hw Z pr l q hR hC hl ?_
    (familyWeight_timeOrdered f hf N a (Eventually.of_forall ha) hz) hc
  filter_upwards [hN,hp,hr] with n he hv hR'
  exact ⟨he,ha n,hv,hZ n,hR'⟩

theorem schwinger_axial_sign (hp : ∀ i, ∀ u ∈ tsupport (f i), ∀ j, 0 < u j 3)
    (hn : Tendsto (fun n => ((N n).val : ℝ) * a n) atTop atTop)
    {S : Type} [MeasurableSpace S] (P : Measure S) (T : S → QuantumTheory)
    (h : ∀ {d : ℕ} (l : Fin d → Field) (φ : 𝓢(Fin d → Space,ℂ)), TimeOrdered φ →
      Integrable (fun s => (T s).schwinger l φ) P ∧
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ)
        atTop (𝓝 (∫ s, (T s).schwinger l φ ∂P)))
    (hd : Tendsto (fun n => orientationDifference (N:=N n) m f (a n) (β n) w (Z n))
        atTop (𝓝 0)) :
    0 ≤ ∫ s, schwingerFamily m f (T s) ∂P := by
  have ht : Tendsto (fun n => (N n).val) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [hn.eventually (eventually_ge_atTop (r:ℝ)),
      hz.eventually (gt_mem_nhds zero_lt_one)] with n hn' ha'
    exact_mod_cast hn'.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ha'.le)
  have hv := eventually_all.mpr fun i => positiveWindow_eventually (hf i) (hp i) N a ha hz hn
  exact schwingerFamily_nonneg m f hf hp N a β w Z ha hz P T h hw hN hn hZ hd
    (family_axial_sign m f hf N a β w hw Z ha hz hN hZ pr b d q hR hB hC hr hi hm hc ht hv)

end
end Paper.Reflection
