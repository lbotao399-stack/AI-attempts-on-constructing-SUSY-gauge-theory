import NativeWindow.Ward

/-! The rotation comparison uses both words at exactly the same lattice and selection. No intertwining on early periods is required. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
open FieldNodes Split Construct LatticeDag.Symmetry

def moves (p : Tendsto m atTop atTop) (op : Selection P.R → Moves) :
    Selection (program P m p).R → Moves := fun s => op (old P p s)

theorem rotate (p : Tendsto m atTop atTop) {R : Renormalization P.tr}
    {op : Selection P.R → Moves} (h : WordRotationO P R (opsOf op)) :
    WordRotationO (program P m p) (truncate R m) (opsOf (moves (P := P) p op)) := by
  intro s a b u v T q k V f g ε z
  let l : BoundsSplit.Word := List.ofFn fun j =>
    ((op (old P p s)).rot (a,b) (V j),turnT T (f j))
  let r : BoundsSplit.Word := List.ofFn fun j => (V j,f j)
  filter_upwards [h (old P p s) a b u v T q k V f g ε z,
    on_pair R p s.hp l,on_pair R p s.hp r] with i w x y
  filter_upwards [w] with N t
  change ‖corrAO (truncate R m) (s.p i) (s.c N) l -
    corrAO (truncate R m) (s.p i) (s.c N) r‖ < ε
  rw [x,y]
  exact t

theorem separated (p : Tendsto m atTop atTop)
    {op : Selection P.R → Moves} {G : Selection (program P m p).R → Points}
    (h : SeparatedWordsO (program P m p) (truncate o.R m) ⟨opsOf (moves (P := P) p op),G⟩) :
    SeparatedWordsO P o.R ⟨opsOf op,fun s => G ((old P p).symm s)⟩ := by
  intro s k V f g ε z
  filter_upwards [h ((old P p).symm s) k V f g ε z,
    on_pair o.R p s.hp (List.ofFn fun j => (V j,f j))] with i w a
  filter_upwards [w] with N t
  rw [← a (s.c N)]
  exact t

end NativeWindow

#print axioms NativeWindow.rotate
#print axioms NativeWindow.separated
