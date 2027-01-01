import NativeStages.Other
import NativeStages.Onsets
import NativeStages.Supply

/-! One local estimate per branch. Choose the growth cap using only that estimate and the label rules. The same cap serves every later choice of theory and operation for these fields. -/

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

theorem transfer_zero (a : Respect B) (tests : ZeroTests B o) :
    ∃ m, Rising 6 m ∧ ∀ l, Below l m → ∀ p : Tendsto l atTop atTop,
      ∀ (op : Selection P.R → Moves) (X : Xi.Auxiliary P) (n : Names),
      QuarterCovariant P.R → OtherData P op B X n o → Massless P B o →
        Massless (program P l p) (notes B l) (fields o p) ∧
        TurnZero (program P l p) (moves (P := P) p op) (notes B l)
          (auxiliary X p) n (fields o p) := by
  obtain ⟨m,g,v⟩ := (robust_zero a 6).mp tests
  refine ⟨m,g,?_⟩
  intro l u p f Y n q b z
  have d := (zero_inputs.mpr ⟨b,tests⟩).toStageData
  obtain ⟨c,r⟩ := v l u p
  exact ⟨massless_data p z,d.give p q r,c⟩

theorem transfer_open (a : Respect B) (tests : BoundedTests B o) :
    ∃ m, Rising 6 m ∧ ∀ l, Below l m → ∀ p : Tendsto l atTop atTop,
      ∀ (op : Selection P.R → Moves) (X : Xi.Auxiliary P) (n : Names),
      QuarterCovariant P.R → OtherData P op B X n o → MassComparisonO o.R o.z (o.notes B) →
        TurnOpen (program P l p) (moves (P := P) p op) (notes B l)
          (auxiliary X p) n (fields o p) := by
  obtain ⟨m,g,v⟩ := (robust_open a 6).mp tests
  refine ⟨m,g,?_⟩
  intro l u p f Y n q b h
  have d := (open_inputs.mpr ⟨b,h,tests⟩).toStageData
  obtain ⟨c,r⟩ := v l u p
  refine ⟨d.give p q r,?_,c⟩
  rw [ordered_notes]
  exact compare (D := o.notes B) (R := o.R) (z := o.z) p h

end NativeStages

#print axioms NativeStages.transfer_zero
#print axioms NativeStages.transfer_open
