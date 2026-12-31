import ThermalWords.MeanGram
import PairedWords.SameKet

/-! The full ordered mass deformation on each strict source packet. Scale the field labels before applying the contact operator. -/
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

def massPacket (D : Notes tr) (i N : ℕ) (μ : Fin 4) (w w' : Word) (m : ℝ)
    (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  order (rescale _ (root m)⁻¹ (fieldProduct D i N μ (doubled D μ w w') U))

theorem massive_packet (D : Notes tr) (hd : 0 < δ)
    (hp : Strict tr i μ δ D.G w) (hq : Strict tr i μ δ D.G w') :
    ∀ᶠ N in atTop, ∀ β u m, m < 1 →
      heatRead β u m (packet D i N μ w w') =
        tilted β u m (massPacket D i N μ w w' m) := by
  filter_upwards [same_comparison D hd hp hq,even_lattice tr i] with N hn he β u m hm
  simp only [heatRead,tilted,linkRead]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro U
  dsimp only
  congr 1
  exact (hn U u m).trans (active_exact (actual_wilson_hermitian U) (wilson_H_J_bilinear U)
    he u hm _)

theorem massive_vacuum (he : Even n) (β u : ℝ) (hm : m < 1) :
    heatRead β u m (1 : Config n → Obs n) = tilted β u m (1 : Config n → Obs n) := by
  simp only [heatRead,tilted,linkRead]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro U
  dsimp only
  congr 1
  simpa only [readObs,Pi.one_apply,adjusted,map_one] using
    measured_exact he hm (1 : Obs n) U u

#print axioms ThermalWords.massPacket
#print axioms ThermalWords.massive_packet
#print axioms ThermalWords.massive_vacuum

end ThermalWords
end
