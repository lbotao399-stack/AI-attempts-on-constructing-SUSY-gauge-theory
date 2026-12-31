import PairedWords.StrictFields
import PairedWords.MicroscopicGrid
import PairedWords.SameKet

/-! The same field polynomial as in the physical numerator, evaluated against the Wilson heat ket. -/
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

def heatRead {n : ℕ} [NeZero n] (β u m : ℝ) (B : Config n → Obs n) : ℂ :=
  let F := bitFermions (occupation (n := n))
  ∫ U, (gaugeDensity β U : ℂ) *
    prepared (readObs F true (B U)) (wilsonH U) u m ∂linkMeasure n

def heatGrid (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (β u m : ℝ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun x y => heatRead β u m (packet D i N μ (W x) (W y))

theorem heat_entry (D : Notes tr) (hd : 0 < δ)
    (hp : Strict tr i μ δ G w) (hq : Strict tr i μ δ G w') :
    ∀ᶠ N in atTop, LinkLaws D i N μ w → ∀ β u m,
      heatRead β u m (packet D i N μ w w') =
        ∫ U : Config (tr.size i N), (gaugeDensity β U : ℂ) *
          prepared (readObs (bitFermions occupation) false
            (linkStar (μ-1) (fieldProduct D i N μ w (mirror (μ-1) U)) * fieldProduct D i N μ w' U))
            (wilsonH U) u m ∂linkMeasure (tr.size i N) := by
  filter_upwards [same_comparison D hd hp hq,boxes tr i] with N eq hn hl β u m
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [eq U u m,joined_link hn hd hp w' hl U]

theorem heat_experiment (D : Notes tr) (hd : 0 < δ)
    (hw : ∀ x, Strict tr i μ δ G (W x)) :
    ∀ᶠ N in atTop, (∀ j, LinkLaws D i N μ (W j)) → ∀ β, 0 ≤ β → ∀ u, 0 ≤ u → ∀ m,
      ∃ E : Experiment (tr.size i N) (μ-1) (Fin k), E.numerator = heatGrid D i N μ W β u m := by
  filter_upwards [boxes tr i,eventually_all.mpr (fun j => physical_fine D hd (hw j)),
    eventually_all.mpr (fun x => eventually_all.mpr (fun y => heat_entry D hd (hw x) (hw y)))]
      with N hn ho he hl β hb u hu m
  obtain ⟨E,eq⟩ := assemble_matrix hn false ho hb hu m
  exact ⟨E,eq.trans (Matrix.ext fun x y => (he x y (hl x) β u m).symm)⟩

#print axioms PairedWords.heatRead
#print axioms PairedWords.heatGrid
#print axioms PairedWords.heat_entry
#print axioms PairedWords.heat_experiment

end PairedWords
end
