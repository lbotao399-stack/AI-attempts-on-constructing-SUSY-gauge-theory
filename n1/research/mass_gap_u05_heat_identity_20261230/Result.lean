import ThermalWords.Identity
import ThermalWords.Weights
import ThermalWords.LoopCriterion
import PairedWords.Result

/-! Thermal identity for the actual sea. Conditional transfer from signed scalar responses to the ordered reflection leaf. -/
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
open XuGap.ActualU1AdmittedPolarityU01
open scoped ComplexOrder

def WordTransfer : Prop :=
  ∀ (tr : Trajectory) (D : Notes tr) (z : Constants), NumberData D z →
    (∀ (i : ℕ) (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) →
        ∀ᶠ N in atTop, ∀ β, 0 ≤ β → ∀ u, 0 ≤ u → ∀ m, 0 ≤ m → m < 1 →
          (massGrid D i N μ W β u m).PosSemidef) ∧
    (Conventions D → (OneSided D ∨ LoopTest D ∨ SignedTest D ∨ ResponseTest D) →
      ReflectionPositiveO D)

theorem word_transfer : WordTransfer := by
  intro tr D z p
  refine ⟨fun _ _ _ hd _ _ hw => mass_positive p hd hw,?_⟩
  intro v t
  rcases t with h|h|h|h
  · exact reflection_of_direction p v h
  · exact reflection_of_local p v h
  · exact reflection_of_signed p v h
  · exact reflection_of_response p v h

def Claim : Prop := HeatIdentity ∧ LocalWeights ∧ WordTransfer

theorem verified : ThermalWords.Claim := ⟨heat_identity,local_weights,word_transfer⟩

#print axioms ThermalWords.WordTransfer
#print axioms ThermalWords.word_transfer
#print axioms ThermalWords.Claim
#print axioms ThermalWords.verified

end ThermalWords
end
