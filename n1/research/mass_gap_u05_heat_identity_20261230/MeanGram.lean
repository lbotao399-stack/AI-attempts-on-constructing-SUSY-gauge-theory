import ThermalWords.GaugeCriterion

/-! Normalize the finite heat matrix by its strictly positive vacuum on the same torus. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open scoped ComplexOrder

def meanGrid (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (β u : ℝ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun x y => thermalMean β u 0 (packet D i N μ (W x) (W y))

theorem mean_gram (he : Even (tr.size i N))
    (h : (heatGrid D i N μ W β u 0).PosSemidef) : Gram (meanGrid D i N μ W β u) := by
  obtain ⟨d,hd,hv⟩ := tilted_positive he β u (m:=0) le_rfl zero_le_one
  unfold meanGrid thermalMean
  simp only [hv,tilted_heat he]
  exact ((gram_iff _).mpr h).divide hd

theorem mean_positive (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, ∀ β, 0 ≤ β → ∀ u, 0 ≤ u → (meanGrid D i N μ W β u).PosSemidef := by
  filter_upwards [even_lattice tr i,p.positive hd hw] with N he hp β hb u hu
  exact (gram_iff _).mp (mean_gram he (hp β hb u hu 0))

#print axioms ThermalWords.meanGrid
#print axioms ThermalWords.mean_gram
#print axioms ThermalWords.mean_positive

end ThermalWords
end
