import NativeWindow.Preserved
import NativeWindow.Design
import NativeWindow.Average
import IndexRoot.Inputs

/-! The torus indices and the Schwinger function survive reindexing. Functions and limit theories on the projected selection space pull back without a new choice. -/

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
def pull {α : Type*} (P : Programme) (p : Tendsto m atTop atTop)
    (f : Selection (program P m p).R → α) : Selection P.R → α :=
  fun s => f ((old P p).symm s)

variable {p : Tendsto m atTop atTop} {G : Selection (program P m p).R → Points}
    {t : Selection (program P m p).R → Mixture}

theorem back {α : Type*} (P : Programme) (p : Tendsto m atTop atTop)
    (f : Selection (program P m p).R → α) (s : Selection (program P m p).R) :
    pull P p f (old P p s) = f s := rfl

theorem forward (P : Programme) (p : Tendsto m atTop atTop)
    (t : Selection (program P m p).R → Mixture) :
    program (withLimit P (pull P p t)) m p = withLimit (program P m p) t := rfl

theorem words (h : LatticeOpen.Words (program P m p) (moves (P := P) p op) (fields o p) G) :
    LatticeOpen.Words P op o (pull P p G) where
  words := separated (o := o) (op := op) p h.words
  smooth := fun s => h.smooth ((old P p).symm s)

theorem theories (h : Theories (program P m p) (moves (P := P) p op) names (fields o p) G t) :
    Theories P op names o (pull P p G) (pull P p t) where
  toWords := words (P := P) (op := op) (o := o) h.toWords
  chosen := fun s => h.chosen ((old P p).symm s)
  named := fun s => h.named ((old P p).symm s)
  supplied := ⟨fun s => h.supplied.numbers ((old P p).symm s),
    fun s => h.supplied.charges ((old P p).symm s)⟩

end NativeStages

#print axioms NativeStages.back
#print axioms NativeStages.forward
#print axioms NativeStages.words
#print axioms NativeStages.theories
