import MassBridge.NearForm

/-! Two different scopes of comparison. A common tail of periods for all in-box pairs gives the original reflection leaf. MassComparisonO suffices for a fixed positive family. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label} {A : Fin k → Fin k → ℂ}
variable {D₀ : Notes tr}

theorem FaceInputs.period_transfer (h : FaceInputs D) (q : PeriodAgreement D D₀) :
    ReflectionPositiveO D₀ := by
  filter_upwards [h.periods,q] with i e a μ δ hd k W hw c η hη
  have t : ∀ j, Strict tr i μ δ D₀.G (W j) := hw
  exact pass_form (X := fun N => matrixAt D i N μ W)
    (Y := fun N => zeroMatrix D₀ i N μ W)
    (fun x y => a μ δ hd _ _ (t x) (t y)) c
    (e μ δ hd k W (fun j => ⟨fun _ _ => Set.mem_univ _,(t j).2⟩) c) η hη

theorem FaceInputs.fixed_family (h : FaceInputs D) (q : AgreesAtZero (restore D) D₀)
    (u : ∀ j, Upper μ (W j)) :
    ∀ᶠ i in atTop, ∀ (c : Fin k → ℂ) (η : ℝ), 0 < η → ∀ᶠ N in atTop,
      CloseForm (fun x y => corrAO D₀.R i N (doubled D μ (W x) (W y))) c η := by
  obtain ⟨δ,e,t⟩ := upper_family tr u
  have m := compare_all q.1 q.2
  have a : ∀ᶠ i in atTop, ∀ x y, Tendsto (fun N => matrixAt D i N μ W x y -
      corrAO D₀.R i N (doubled D μ (W x) (W y))) atTop (𝓝 0) :=
    eventually_all.mpr fun x => eventually_all.mpr fun y => m _ (upper_doubled D (u x) (u y))
  filter_upwards [t,h.periods,a] with i w f r c
  exact pass_form (X := fun N => matrixAt D i N μ W)
    (Y := fun N x y => corrAO D₀.R i N (doubled D μ (W x) (W y))) r c (f μ δ e k W w c)

#print axioms MassBridge.FaceInputs.period_transfer
#print axioms MassBridge.FaceInputs.fixed_family

end MassBridge
end
