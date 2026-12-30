import SelectedSector.UndividedWave
import XuGap.ActualU03GaugeReading948

/-! The real coupling of Occupied trajectory (2) and both paired
coefficients of Occupied readings (2) are read from the same ket.
The projection and the subtractions are fixed before the fit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open Metric ActualU03WaveFit948

open ActualU03GaugeReading948

structure PairedStep (X U : Type*) where
  push : X → ℂ → ℂ → X
  body : X → ℂ
  leg : X → ℂ
  scalar : X → U → ℝ
  G : (U → ℝ) →ₗ[ℝ] ℝ
  action : U → ℝ
  loop : U → ℝ
  occupied : U → ℝ
  constant : ∀ c, G (fun _ => c) = 0
  response : G action ≠ 0

variable {X U : Type*} (T : PairedStep X U)

def PairedStep.gauge (Y : X) : ℝ :=
  T.G (-T.scalar Y - T.loop - T.occupied) / T.G T.action

def PairedStep.normalized (Y : X) (β : ℂ) : Prop :=
  β.im = 0 ∧ ∃ u : ℝ, ∃ R : U → ℝ, T.G R = 0 ∧
    T.scalar Y = logLine u β.re T.action T.loop T.occupied R

theorem PairedStep.read {Y : X} {β : ℂ} (h : T.normalized Y β) :
    (T.gauge Y : ℂ) = β := by
  obtain ⟨hi,u,R,hR,e⟩ := h
  rw [gauge,e,exact_gauge_read T.G T.action T.loop T.occupied R u β.re
    T.constant hR T.response]
  exact Complex.ext rfl hi.symm

def PairedStep.transition (Y : X) (β : ℂ) (Z : X) (γ : ℂ) : Prop :=
  ∃ H : WaveEstimate (T.body ∘ T.push Y β) (T.leg ∘ T.push Y β),
    Z = T.push Y β H.disk.fitted ∧ T.normalized Z γ

theorem PairedStep.unique {Y Z W : X} {β γ δ : ℂ} (h : T.transition Y β Z γ)
    (k : T.transition Y β W δ) : Z = W ∧ γ = δ := by
  obtain ⟨H,e,hZ⟩ := h
  obtain ⟨K,f,hW⟩ := k
  have he : Z = W := by rw [e,f,H.same K]
  rw [← T.read hZ,← T.read hW,he]
  exact ⟨rfl,rfl⟩

theorem PairedStep.output {Y Z : X} {β γ : ℂ} (h : T.transition Y β Z γ) :
    T.body Z ≠ 0 ∧ T.leg Z = 0 ∧ (T.gauge Z : ℂ) = γ := by
  obtain ⟨H,rfl,hZ⟩ := h
  exact ⟨H.nonzero H.disk.fitted (closedBall_subset_closedBall
    (half_le_self H.pos.le) H.disk.measured.1),H.vanish,T.read hZ⟩

#print axioms XuGap.SelectedSector.PairedStep
#print axioms XuGap.SelectedSector.PairedStep.gauge
#print axioms XuGap.SelectedSector.PairedStep.normalized
#print axioms XuGap.SelectedSector.PairedStep.read
#print axioms XuGap.SelectedSector.PairedStep.transition
#print axioms XuGap.SelectedSector.PairedStep.unique
#print axioms XuGap.SelectedSector.PairedStep.output
end XuGap.SelectedSector
