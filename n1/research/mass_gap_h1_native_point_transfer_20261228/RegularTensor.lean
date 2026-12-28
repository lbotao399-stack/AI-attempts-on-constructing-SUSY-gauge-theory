import D4Bridge.LocalOrbit

/-! A single energy-regular native limit for each dyadic selection
suffices. Its local measurements are constructed with one fixed seed. -/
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

def DyadicRegular (ha : FifthBound (X.fields.form a)) : Prop :=
  ∀ u : ℕ → ℕ, StrictMono u →
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      RegularRows X a (dyadicEnergy ∘ u) U (fun i => dyadic_pos (u i))
        (fun i => dyadic_le_one (u i)) ha

theorem regular_readings (w : WardLocality X.fields) (ha : FifthBound (X.fields.form a))
    (h : DyadicRegular X a ha) : DyadicReadings X a ha := by
  intro u hu
  obtain ⟨U,hU,r⟩ := h u hu
  exact ⟨U,hU,unitSeed,_,seed_bound,local_orbit X a _ U _ _ ha w r unitSeed⟩

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem regular_tensor (b : κ → ι) (w : WardLocality X.fields)
    (h : ∀ j, FifthBound (X.fields.form (b j))) (hv : ∀ j, VacuumSmall X (b j))
    (hr : ∀ j, DyadicRegular X (b j) (h j)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), magnitude (fun j => originOp (X.fields.form (b j))) E ≤ δ * E^5 :=
  native_tensor X b w h hv (fun j => regular_readings X (b j) w (h j) (hr j)) δ hδ

#print axioms XuGap.NativeSchwartz.DyadicRegular
#print axioms XuGap.NativeSchwartz.regular_readings
#print axioms XuGap.NativeSchwartz.regular_tensor
end XuGap.NativeSchwartz
