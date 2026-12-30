import PairedWords.WordHeat
import PairedWords.Comparison

/-! A common packet with the physical and auxiliary integrals written side by side. No further hypothesis on a fixed heat experiment. -/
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

def originalRead {n : ℕ} [NeZero n] (β : ℝ) (B : Config n → Obs n) : ℂ :=
  ∫ U, (gaugeDensity β U : ℂ) * berezin U 0 (B U) ∂linkMeasure n

theorem original_entry (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (x y : Fin k) :
    rawMatrix D i N μ W x y =
      originalRead (tr.β i N) (packet D i N μ (W x) (W y)) := by
  simp only [rawMatrix,rawA,originalRead,packet,Pi.list_prod_apply,shiftList,List.map_map]
  rfl

theorem heat_positive (D : Notes tr) (hd : 0 < δ)
    (hw : ∀ x, Strict tr i μ δ G (W x)) :
    ∀ᶠ N in atTop, (∀ j, LinkLaws D i N μ (W j)) → ∀ β, 0 ≤ β → ∀ u, 0 ≤ u → ∀ m,
      (heatGrid D i N μ W β u m).PosSemidef := by
  filter_upwards [heat_experiment D hd hw,boxes tr i] with N hN hn h β hb u hu m
  obtain ⟨E,he⟩ := hN h β hb u hu m
  rw [← he]
  exact E.psd hn

def Coefficients (D : Notes tr) (i : ℕ) (μ : Fin 4) : Prop :=
  ∀ N, ∀ V ∈ D.G, covariantAt D i N μ V

def Gridded (D : Notes tr) (i : ℕ) (μ : Fin 4) : Prop :=
  ∀ V ∈ D.G, ∀ᶠ N in atTop, GridStar D i N μ V

theorem grid_laws (h : Coefficients D i μ) (hs : Gridded D i μ)
    (hw : Strict tr i μ δ D.G w) : ∀ᶠ N in atTop, LinkLaws D i N μ w := by
  apply (eventually_all_finite w.finite_toSet).mpr
  intro p hp
  exact (hs p.1 (hw.1 p hp)).mono fun N hN => ⟨h N p.1 (hw.1 p hp),hN⟩

#print axioms PairedWords.originalRead
#print axioms PairedWords.original_entry
#print axioms PairedWords.heat_positive
#print axioms PairedWords.Coefficients
#print axioms PairedWords.Gridded
#print axioms PairedWords.grid_laws

end PairedWords
end
