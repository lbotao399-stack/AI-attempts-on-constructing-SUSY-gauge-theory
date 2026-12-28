import D4Bridge.NativeReadings

/-! Select a cofinal ultrafilter on each dyadic subsequence.
The measurement conditions use the actual charges of that limit. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)

def DyadicReadings (ha : FifthBound (X.fields.form a)) : Prop :=
  ∀ u : ℕ → ℕ, StrictMono u →
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ (seed : ShortSeed (1/16)) (K : ℝ), 0 ≤ K ∧
        NativeReadings X a (dyadicEnergy ∘ u) U (fun i => dyadic_pos (u i))
          (fun i => dyadic_le_one (u i)) ha seed K

theorem dyadic_zero (u : ℕ → ℕ) (hu : StrictMono u) :
    Tendsto (dyadicEnergy ∘ u) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp hu.tendsto_atTop

theorem selected_native (w : WardLocality X.fields) (ha : FifthBound (X.fields.form a))
    (hv : VacuumSmall X a) (hr : DyadicReadings X a ha) : SelectedData X a ha := by
  intro u hu
  obtain ⟨U,hU,seed,K,hK,h⟩ := hr u hu
  exact ⟨U,native_data X a _ U _ _ ha hU (dyadic_zero u hu) w hv seed hK h⟩

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem native_tensor (b : κ → ι) (w : WardLocality X.fields)
    (h : ∀ j, FifthBound (X.fields.form (b j))) (hv : ∀ j, VacuumSmall X (b j))
    (hr : ∀ j, DyadicReadings X (b j) (h j)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), magnitude (fun j => originOp (X.fields.form (b j))) E ≤ δ * E^5 :=
  physical_tensor X b h (fun j => selected_native X (b j) w (h j) (hv j) (hr j)) δ hδ

#print axioms XuGap.NativeSchwartz.DyadicReadings
#print axioms XuGap.NativeSchwartz.dyadic_zero
#print axioms XuGap.NativeSchwartz.selected_native
#print axioms XuGap.NativeSchwartz.native_tensor
end XuGap.NativeSchwartz
