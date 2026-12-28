import D4Bridge.DyadicLimit
import D4Bridge.PhysicalDecay

/-!
# Dyadic inputs for a physical tensor

The testing data may depend on the component and the choice of
scales. Within a choice all local measurements use the same Ward
core, profile, seed and cost. No separate field compression or
density assumption appears in the hypotheses.
-/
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

def PhysicalData (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    (ha : FifthBound (X.fields.form a)) : Prop :=
  ∃ (G : Superalgebra (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth)
    (grade : Grading (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth)
    (_w : WardCore G grade)
    (cut : EnergyCut (G.P 0) (actualJointSpectrum U S e (fun i => (he i).le) he).cut)
    (K : ℝ) (seed : ShortSeed (1/16)) (h : Momentum → ℝ),
    0 ≤ K ∧ (∀ x, 0 ≤ h x) ∧ Continuous h ∧ Integrable h ∧ 0 < h 0 ∧
      (∫ x,h x) = 1 ∧ PhysicalInput X a e U seed h he hu ha G grade cut K

def SelectedData (ha : FifthBound (X.fields.form a)) : Prop :=
  ∀ u : ℕ → ℕ, StrictMono u → ∃ U : Ultrafilter ℕ,
    PhysicalData X a (dyadicEnergy ∘ u) U (fun i => dyadic_pos (u i))
      (fun i => dyadic_le_one (u i)) ha

variable (ha : FifthBound (X.fields.form a))

theorem data_limit (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    (data : PhysicalData X a e U he hu ha) :
    Tendsto (fun i => ‖originOp (X.fields.form a) (e i)‖ / (e i)^5)
      (U : Filter ℕ) (𝓝 0) := by
  obtain ⟨G,grade,w,cut,K,seed,h,hk,hh,hc,hi,h0,hm,hs⟩ := data
  exact physical_decay X a e U he hu ha G grade w cut hk seed h hh hc hi h0 hm hs

theorem selected_limit (data : SelectedData X a ha) :
    Tendsto (fun n => ‖originOp (X.fields.form a) (dyadicEnergy n)‖ / dyadicEnergy n ^ 5)
      atTop (𝓝 0) := by
  apply select_zero
  intro u hu
  obtain ⟨U,hU⟩ := data u hu
  exact ⟨U,data_limit X a _ ha U _ _ hU⟩

theorem all_ultrafilter_limit (data : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    PhysicalData X a dyadicEnergy U dyadic_pos dyadic_le_one ha) :
    Tendsto (fun n => ‖originOp (X.fields.form a) (dyadicEnergy n)‖ / dyadicEnergy n ^ 5)
      atTop (𝓝 0) :=
  (tendsto_iff_ultrafilter _ _ _).mpr (fun U hU =>
    data_limit X a _ ha U _ _ (data U hU))

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem physical_tensor (b : κ → ι) (h : ∀ j, FifthBound (X.fields.form (b j)))
    (data : ∀ j, SelectedData X (b j) (h j)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), magnitude (fun j => originOp (X.fields.form (b j))) E ≤ δ * E^5 := by
  filter_upwards [eventually_all.mpr (fun j =>
    dyadic_small (selected_limit X (b j) (h j) (data j)) δ hδ)] with E hE
  exact Finset.sup'_le _ _ (fun j _ => hE j)

#print axioms XuGap.NativeSchwartz.PhysicalData
#print axioms XuGap.NativeSchwartz.SelectedData
#print axioms XuGap.NativeSchwartz.data_limit
#print axioms XuGap.NativeSchwartz.selected_limit
#print axioms XuGap.NativeSchwartz.all_ultrafilter_limit
#print axioms XuGap.NativeSchwartz.physical_tensor
end XuGap.NativeSchwartz
