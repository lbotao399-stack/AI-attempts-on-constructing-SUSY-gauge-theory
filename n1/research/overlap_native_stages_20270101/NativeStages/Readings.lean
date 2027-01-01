import NativeStages.Reindex
import NativeStages.Sequences

/-! Use the original mass, the mass-zero A expectation and the periodic expectation separately. The same refinement works for all three. -/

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
open LatticeDag.Xi

theorem zero_cut (X : LatticeGap.Xi.Auxiliary P) (p : Tendsto m atTop atTop)
    (i N : ℕ) (w : BoundsSplit.Word) :
    corr0 (auxiliary X p) i N w = corr0 X i N (cut (m i) w) := by
  unfold corr0 cut
  apply congrArg (LatticeGap.expect (P.tr.β i N) 0)
  funext U
  rw [List.map_map]
  rfl

variable {p : Tendsto m atTop atTop}

theorem on_A (s : Selection (program P m p).R) {q : ℕ → ℕ}
    (u : StrictMono q) (e : ℕ → ℕ) (l : BoundsSplit.Word) :
    Later (fun i N => corrA (program P m p).R (s.p (q i)) (s.c (e N)) l)
      (fun i N => corrA P.R (s.p (q i)) (s.c (e N)) l) := by
  filter_upwards [(s.hp.comp u).tendsto_atTop.eventually (list_fixed p l)] with i h
  intro N
  exact (plain_mean P.R m _ _ l).trans (congrArg (corrA P.R _ _) h)

theorem on_zero (X : LatticeGap.Xi.Auxiliary P) (s : Selection (program P m p).R)
    {q : ℕ → ℕ} (u : StrictMono q) (e : ℕ → ℕ) (l : BoundsSplit.Word) :
    Later (fun i N => corr0 (auxiliary X p) (s.p (q i)) (s.c (e N)) l)
      (fun i N => corr0 X (s.p (q i)) (s.c (e N)) l) := by
  filter_upwards [(s.hp.comp u).tendsto_atTop.eventually (list_fixed p l)] with i h
  intro N
  exact (zero_cut X p _ _ l).trans (congrArg (corr0 X _ _) h)

theorem on_P (X : LatticeGap.Xi.Auxiliary P) (s : Selection (program P m p).R)
    {q : ℕ → ℕ} (u : StrictMono q) (e : ℕ → ℕ) (l : BoundsSplit.Word) :
    Later (fun i N => (auxiliary X p).corr (s.p (q i)) (s.c (e N)) l)
      (fun i N => X.corr (s.p (q i)) (s.c (e N)) l) := by
  filter_upwards [(s.hp.comp u).tendsto_atTop.eventually (list_fixed p l)] with i h
  intro N
  exact (magnetic_correlation X p _ _ l).trans (congrArg (X.corr _ _) h)

end NativeStages

#print axioms NativeStages.zero_cut
#print axioms NativeStages.on_A
#print axioms NativeStages.on_zero
#print axioms NativeStages.on_P
