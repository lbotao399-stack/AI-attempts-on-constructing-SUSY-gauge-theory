import SectorRunning.Weights

/-! One positive spectral measure for two smearings and an interior value. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
variable {r : ℝ}

def Laplace (μ : Measure Plane) (f : Plane → ℝ) (z : ℂ) : Prop :=
  Integrable f μ ∧ z = (↑(∫ x, f x ∂μ) : ℂ)

def Spectrum (r t u : ℝ) (sm : Bool → ℂ) (z : ℂ) : Prop :=
  ∃ (b : Disk r) (μ : Measure Plane), (∀ᵐ x ∂μ, 0 ≤ x.2 ∧ x.2 ≤ x.1) ∧
    Laplace μ (heat u) z ∧ ∀ i, Laplace μ (b.weight t i) (sm i)

theorem Spectrum.bounds {t u : ℝ} {sm : Bool → ℂ} {z : ℂ}
    (h : Spectrum r t u sm z) (hd : |u - t| ≤ r) :
    z = ↑z.re ∧ (sm false).re ≤ z.re ∧ z.re ≤ (sm true).re := by
  obtain ⟨b,μ,hx,⟨hi,he⟩,hs⟩ := h
  rw [he,(hs false).2,(hs true).2,ofReal_re,ofReal_re,ofReal_re]
  exact ⟨rfl,integral_mono_ae (hs false).1 hi (hx.mono fun x h => (b.point_bounds hd h).1),
    integral_mono_ae hi (hs true).1 (hx.mono fun x h => (b.point_bounds hd h).2)⟩

theorem Spectrum.limit {r u : ℕ → ℝ} {t c : ℝ} {sm : ℕ → Bool → ℂ} {z : ℕ → ℂ}
    (h : ∀ᶠ n in atTop, Spectrum (r n) t (u n) (sm n) (z n))
    (hd : ∀ᶠ n in atTop, |u n - t| ≤ r n)
    (hs : ∀ i, Tendsto (fun n => sm n i) atTop (𝓝 (c:ℂ))) :
    Tendsto z atTop (𝓝 (c:ℂ)) := by
  have ha := (h.and hd).mono (fun _ hn => hn.1.bounds hn.2)
  have hi (i : Bool) : Tendsto (fun n => (sm n i).re) atTop (𝓝 c) :=
    (continuous_re.tendsto _).comp (hs i)
  have hz : Tendsto (fun n => (z n).re) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hi false) (hi true)
      (ha.mono fun _ hx => hx.2.1) (ha.mono fun _ hx => hx.2.2)
  exact ((continuous_ofReal.tendsto _).comp hz).congr' (ha.mono fun _ hx => hx.1.symm)

#print axioms SectorRunning.Laplace
#print axioms SectorRunning.Spectrum
#print axioms SectorRunning.Spectrum.bounds
#print axioms SectorRunning.Spectrum.limit

end SectorRunning
end
