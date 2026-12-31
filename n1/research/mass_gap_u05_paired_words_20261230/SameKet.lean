import PairedWords.ContactPacket
import PairedWords.Prepared

/-! No change of the ket or of the source scalar. This is pointwise in the gauge field. -/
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

theorem same_ket (D : Notes tr) (hd : 0 < δ)
    (hp : Strict tr i μ δ G w) (hq : Strict tr i μ δ G w') :
    ∀ᶠ N in atTop, ∀ (U : Config (tr.size i N)) (A : Type) [NormedRing A] [NormedAlgebra ℂ A]
        (F : Fermions (Slot (tr.size i N)) A), Filled F occupation → ∀ T : A,
      F.vacuum (readObs F true (packet D i N μ w w' U) * T) =
      F.vacuum (readObs F false (fieldProduct D i N μ (doubled D μ w w') U) * T) := by
  filter_upwards [order_packet D hd hp hq] with N hn U A _ _ F hf T
  exact (congrArg (fun X => F.vacuum (readObs F true X * T)) (hn U)).trans
    (contact_reading F hf _ T)

theorem same_comparison (D : Notes tr) (hd : 0 < δ)
    (hp : Strict tr i μ δ G w) (hq : Strict tr i μ δ G w') :
    ∀ᶠ N in atTop, ∀ (U : Config (tr.size i N)) (u m : ℝ),
      let F := bitFermions (occupation (n := tr.size i N))
      prepared (readObs F true (packet D i N μ w w' U)) (wilsonH U) u m =
      prepared (readObs F false (fieldProduct D i N μ (doubled D μ w w') U)) (wilsonH U) u m := by
  filter_upwards [same_ket D hd hp hq] with N hn U u m
  dsimp only
  rw [prepared_eq,prepared_eq]
  exact hn U _ _ (bit_filled _) _

#print axioms PairedWords.same_ket
#print axioms PairedWords.same_comparison

end PairedWords
end
