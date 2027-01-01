import NativeStages.Rebuild

/-! Supply the old two branches by one new programme. The lattice, the list of names and the selection functions agree for both flux and contact. -/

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
open IndexRoot Recon.Quarter

theorem StageOpen.supply (h : StageOpen P op B X names o)
    (r : Respect B) (q : QuarterCovariant P.R) :
    ∃ m, ∃ a : Rising 6 m, TurnOpen (program P m a.2.2) (moves (P := P) a.2.2 op)
      (notes B m) (auxiliary X a.2.2) names (fields o a.2.2) := by
  obtain ⟨m,a,c,g⟩ := (exact_test r 6).mp h.ready
  refine ⟨m,a,h.toStageData.give a.2.2 q g,?_,c⟩
  rw [ordered_notes]
  exact compare (D := o.notes B) (R := o.R) (z := o.z) a.2.2 h.massComparison

theorem StageZero.supply (h : StageZero P op B X names o)
    (r : Respect B) (q : QuarterCovariant P.R) (z : Massless P B o) :
    ∃ m, ∃ a : Rising 6 m, Massless (program P m a.2.2) (notes B m) (fields o a.2.2) ∧
      TurnZero (program P m a.2.2) (moves (P := P) a.2.2 op)
        (notes B m) (auxiliary X a.2.2) names (fields o a.2.2) := by
  obtain ⟨m,a,c,g⟩ := (zero_exact r z 6).mp h.ready
  exact ⟨m,a,massless_data a.2.2 z,h.toStageData.give a.2.2 q g,c.zero⟩

end NativeStages

#print axioms NativeStages.StageOpen.supply
#print axioms NativeStages.StageZero.supply
