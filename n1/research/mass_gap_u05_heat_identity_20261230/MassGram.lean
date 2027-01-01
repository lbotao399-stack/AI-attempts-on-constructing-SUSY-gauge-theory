import ThermalWords.MassPacket

/-! Matrix positivity of the massive soft Berezin functional with its exact external heat weight. -/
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
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU2SpinReality
open scoped ComplexOrder
variable {w w' : Word}

def massGrid (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (β u m : ℝ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun x y => thermalMean β u m (massPacket D i N μ (W x) (W y) m)

theorem mass_positive (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, ∀ β, 0 ≤ β → ∀ u, 0 ≤ u → ∀ m, 0 ≤ m → m < 1 →
      (massGrid D i N μ W β u m).PosSemidef := by
  have f := eventually_all.mpr fun x => eventually_all.mpr fun y =>
    massive_packet D hd (hw x) (hw y)
  filter_upwards [f,even_lattice tr i,p.positive hd hw] with N hn he hp β hb u hu m hm h1
  obtain ⟨d,hd',hv⟩ := tilted_positive he β u hm h1.le
  apply (gram_iff _).mp
  have h := ((gram_iff _).mpr (hp β hb u hu m)).divide hd'
  have e : (massGrid D i N μ W β u m : Fin k → Fin k → ℂ) =
      fun x y => heatGrid D i N μ W β u m x y / (d:ℂ) := by
    funext x y
    simp only [massGrid,thermalMean,hv,heatGrid,hn x y β u m h1]
  rw [e]
  exact h

theorem heat_mass_pos (he : Even n) (β u : ℝ) (hm : 0 ≤ m) (h1 : m < 1) :
    ∃ t : ℝ, 0 < t ∧ heatRead β u m (1 : Config n → Obs n) = (t:ℂ) := by
  rw [massive_vacuum he _ _ h1]
  exact tilted_positive he β u hm h1.le

#print axioms ThermalWords.massGrid
#print axioms ThermalWords.mass_positive
#print axioms ThermalWords.heat_mass_pos

end ThermalWords
end
