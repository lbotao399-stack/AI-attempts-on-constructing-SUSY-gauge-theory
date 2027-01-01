import NativeStages.Conditions
import NativeStages.Points
import NativeStages.Box
import NativeStages.Compare
import NativeStages.ZeroP
import NativeStages.Current
import NativeStages.Spectra

/-! Keep every physical premise on the unprojected data. Pull the variable functions and theories back before calling any of the original suppliers. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}
open IndexRoot

theorem StageData.give (h : StageData P op B X names o)
    (p : Tendsto m atTop atTop) (q : Recon.Quarter.QuarterCovariant P.R)
    (e : ReflectionPositiveO ((fields o p).notes (notes B m))) :
    TurnData (program P m p) (moves (P := P) p op) (notes B m)
      (auxiliary X p) names (fields o p) where
  manyFields := by rw [ordered_notes]; exact many (D := o.notes B) p h.manyFields
  reflectionPositive := e
  derivatives G a := NativeStages.derivatives (op := op) (G := G) (p := p) (P := P)
    (h.derivatives (pull P p G) (words (o := o) (op := op) a))
  wordRotation := word_rotate (P := P) (op := op) (o := o) p h.wordRotation
  latticeRotations G a z v _ := lattice_rotations (op := op) (G := G) (p := p) (P := P)
    (h.latticeRotations (pull P p G) (words (o := o) (op := op) a) z (box p v) q)
  fluxFormula := flux_formula (D := B) p h.fluxFormula
  sectorFreeLimit G t a := sectors (P := withLimit P (pull P p t)) p
    (h.sectorFreeLimit _ _ (theories (op := op) (o := o) a))
  stagedFrame G t a := frames (P := withLimit P (pull P p t)) p
    (h.stagedFrame _ _ (theories (op := op) (o := o) a))
  charged G t a := NativeStages.charged (P := withLimit P (pull P p t)) p
    (h.charged _ _ (theories (op := op) (o := o) a))
  expansionBound G t a := expansion (P := withLimit P (pull P p t)) p
    (h.expansionBound _ _ (theories (op := op) (o := o) a))
  wardBeside := ward (P := P) (R := o.R) p h.wardBeside
  stressWard G t a := stress (P := withLimit P (pull P p t)) p
    (h.stressWard _ _ (theories (op := op) (o := o) a))
  measuredLaw G t a b := measured (P := withLimit P (pull P p t)) p
    (h.measuredLaw _ _ (theories (op := op) (o := o) a)
      (facts (P := P) (op := op) (t := t) (G := G) (p := p) b))
  turn := (NativeWindow.turn (R := o.R0) p B.G).mpr h.turn
  signal := (NativeWindow.signal X p).mpr h.signal
  periodicEstimate := (periodic X p).mpr h.periodicEstimate
  nullOnP G t a := zeroP (X := auxOf X (pull P p t)) p
    (h.nullOnP _ _ (theories (op := op) (o := o) a))
  sameExpansion G t a := same_expansion (X := auxOf X (pull P p t)) p
    (h.sameExpansion _ _ (theories (op := op) (o := o) a))

end NativeStages

#print axioms NativeStages.StageData.give
