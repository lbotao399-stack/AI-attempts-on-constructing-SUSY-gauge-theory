import NativeStages.Observations

/-! The choice of direct or averaged scalar data is fixed throughout each comparison. -/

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

def ScalarInput (avg : Bool) (X : Xi.Auxiliary P) (B : Notes P.tr) : Prop :=
  if avg then ∃ c, AveragedRenorm X B c else OneMap.Renorm X B

theorem ScalarInput.respects {avg : Bool} (h : ScalarInput avg X B) : Respect B := by
  cases avg
  · exact respect (X := X) h
  · obtain ⟨c,r⟩ := (show ∃ c, AveragedRenorm X B c from h)
    exact respect_average r

theorem ScalarInput.preserve {avg : Bool} (h : ScalarInput avg X B) (a : Rising 6 m) :
    ScalarInput avg (auxiliary X a.2.2) (notes B m) := by
  cases avg
  · exact keep_renorm a (show OneMap.Renorm X B from h)
  · obtain ⟨c,r⟩ := (show ∃ c, AveragedRenorm X B c from h)
    exact (show ∃ c, AveragedRenorm (auxiliary X a.2.2) (notes B m) c from ⟨_,averaged a r⟩)

abbrev InputTest := ∀ (P : Programme), (Selection P.R → Moves) → Notes P.tr →
  Xi.Auxiliary P → Names → Ordered.Fields P → Prop

def AtZero (T : InputTest) : InputTest := fun P op B X n o =>
  Massless P B o ∧ T P op B X n o

def Attainable (T : InputTest) (avg : Bool) (w : Observations) : Prop :=
  ∃ (P : Programme), ∃ op B X n o, observations P op B X n = w ∧
    (∃ r : ℕ, B.a₀ = 1 / (32 * 3 ^ r)) ∧ ScalarInput avg X B ∧ ListConditions n ∧
    Recon.Quarter.QuarterConditions P.R n ∧ T P op B X n o

end NativeStages

#print axioms NativeStages.ScalarInput.respects
#print axioms NativeStages.ScalarInput.preserve
