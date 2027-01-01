import ColumnTwist.Sea
import ColumnTwist.Coincident

/-! Zero-mass occupied readings on the original gauge support. The support condition supplies the rank residue, including singular compressions. Basis and scalar normalization are immaterial. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace ColumnTwist

open PairedWords LatticeDag.Ordered
open LatticeGap (Obs Raw polyAt)
open LatticeCharacter OrderedIndex

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
local notation "n" => r.geometry.n

def at_bra (K : Mat (State (Slot n))) (P : Obs n) :=
  (vacuumF n).vacuum (readObs (vacuumF n) true (order P) * K)

theorem read_fixed {K : Mat (State (Slot n))} (h : turn K = K) (P : Obs n) :
    at_bra r K (twist n Complex.I P) = at_bra r K P := by
  rw [at_bra,← rotate_contact,← h,← map_mul,h]
  exact fixed_read _ _

theorem original_site (h : gaugeDensity r.beta U ≠ 0)
    {K : Mat (State (Slot n))} (hk : K ∈ Submodule.span ℂ (Set.range (basisKet r U)))
    (a : ℝ) (x : Site n) (P : Raw) :
    at_bra r K (polyAt a U x (rawQuarter P)) = at_bra r K (polyAt a U x P) := by
  rw [← OrderedIndex.quarter_site]
  exact read_fixed r (on_span r U h hk) _

open LatticeDag.Compact LatticeDag.Exchange

theorem original_product (h : gaugeDensity r.beta U ≠ 0)
    {J : Type} {s : J → Set (Site n)} {P : J → Obs n} {w : List J}
    (p : ∀ j ∈ w, P j ∈ localized (s j))
    (d : w.Pairwise (fun a b => Disjoint (s a) (s b)))
    {z : ℂ} (e : twist n Complex.I (w.map P).prod = z • (w.map P).prod) (u : z ≠ 1)
    {K : Mat (State (Slot n))} (hk : K ∈ Submodule.span ℂ (Set.range (basisKet r U))) :
    (vacuumF n).vacuum (readObs (vacuumF n) true
        (w.map fun j => order (P j)).prod * K) = 0 :=
  killed p d e u (on_span r U h hk)

end ColumnTwist

#print axioms ColumnTwist.read_fixed
#print axioms ColumnTwist.original_site
#print axioms ColumnTwist.original_product
