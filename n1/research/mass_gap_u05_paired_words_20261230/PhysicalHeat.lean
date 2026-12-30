import PairedWords.StarNumber

/-! Direct application to the mean-over-cell prescription. One threshold works for every comparison mass, nonnegative heat time and gauge coupling. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {tr : Trajectory} {i N d : ℕ} {p q : Mark} {l : Word} {δ : ℝ}
variable {D : Notes tr}
open TwistedVacuum
variable {μ : Fin 4} {G : Set Label} {w w' : Word}
open scoped ComplexOrder
variable {k : ℕ} {W : Fin k → Word} {β u : ℝ}
open LatticeDag.Symmetry LatticeDag.OneMap

structure NumberData (D : Notes tr) (z : Constants) : Prop where
  notes : Covariant D.R
  reflection : ∀ μ V, D.θ μ V = lrefl (μ-1) V
  scalar : ∀ i N V f, D.z i N V f = averagedNumber (massless tr) i N (z i N V) f
  mirror : ∀ μ i N V γ, z i N (lrefl μ V) γ = LatticeDag.Symmetry.sign μ γ * star (z i N V γ)

variable {z : Constants}

theorem NumberData.valid (h : NumberData D z) (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, ∀ j, LinkLaws D i N μ (W j) :=
  eventually_all.mpr fun j => grid_laws (exact_coefficients h.notes h.reflection)
    (number_gridded h.reflection h.scalar h.mirror) (hw j)

theorem NumberData.positive (h : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, ∀ β, 0 ≤ β → ∀ u, 0 ≤ u → ∀ m,
      (heatGrid D i N μ W β u m).PosSemidef := by
  filter_upwards [heat_positive D hd hw,h.valid hw] with N hp hc
  exact hp hc

theorem NumberData.experiment (h : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, ∀ β, 0 ≤ β → ∀ u, 0 ≤ u → ∀ m,
      ∃ E : Experiment (tr.size i N) (μ-1) (Fin k), E.numerator = heatGrid D i N μ W β u m := by
  filter_upwards [heat_experiment D hd hw,h.valid hw] with N hp hc
  exact hp hc

#print axioms PairedWords.NumberData
#print axioms PairedWords.NumberData.valid
#print axioms PairedWords.NumberData.positive
#print axioms PairedWords.NumberData.experiment

end PairedWords
end
