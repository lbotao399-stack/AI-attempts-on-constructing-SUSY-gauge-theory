import MassLift.Moving
import LatticeDag.Prescriptions

/-! From the comparison leaf to the actual mass-zero words. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
/-- The massless dictionary is the one used on P. Mass comparison
concerns P.R and D.R and puts no condition on an unrelated X.R0. -/
structure Aligned (X : Auxiliary P) (D : Notes P.tr) : Prop where
  same : D.R.ren = X.R0.ren
  span : Submodule.span ℂ D.G = ⊤
  bounded : ScalarCentred D
  comparison : MassComparison P.R (tiedScalar P.R D) D

theorem apart_ofFn {k : ℕ} {f : Fin k → Test} (h : SepA (List.ofFn f)) :
    Apart f := by
  have hd := h.2
  rw [List.pairwise_ofFn] at hd
  exact ⟨fun j => h.1 _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩), fun _ _ hij => hd hij⟩

theorem Aligned.field (a : Aligned X D) (i N : ℕ) (V : Label) (f : Test) :
    field0 X i N V f = D.R.field i N V f := by
  have e : D.R.smear i N V f = X.R0.smear i N V f := by
    funext U
    simp only [Renormalization.smear, a.same]
    rfl
  funext U
  rw [Renormalization.field, e]
  rfl

theorem Aligned.tuple (a : Aligned X D) {k : ℕ} (U : Fin k → ℕ → ℕ → Label)
    (hu : ∀ j, Moving (U j)) {f : Fin k → Test} (hf : SepA (List.ofFn f)) :
    Vanish fun i N =>
      corr0 X i N (BoundsSplit.word (fun j => U j i N) f) -
        corrA P.R i N (BoundsSplit.word (fun j => U j i N) f) := by
  apply (moving_compare a.span a.bounded a.comparison U hu (apart_ofFn hf)).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun N => by
    simp only [corr0, corrA, BoundsSplit.word, List.map_ofFn, Function.comp_def, a.field]
    rfl

theorem Aligned.late (a : Aligned X D) {l : Word} (hl : SepA (tests l)) :
    Vanish fun i N => corr0 X i N l - corrA P.R i N l := by
  let U : Fin l.length → ℕ → ℕ → Label := fun j _ _ => (l.get j).1
  let f : Fin l.length → Test := fun j => (l.get j).2
  have e : List.ofFn f = tests l := by
    conv_rhs => rw [tests, ← List.ofFn_get l, List.map_ofFn]
    rfl
  have key := a.tuple U (fun _ => Moving.fixed _) (show SepA (List.ofFn f) by rwa [e])
  refine key.congr (Eventually.of_forall fun i => Eventually.of_forall fun N => ?_)
  have w : BoundsSplit.word (fun j => U j i N) f = l := List.ofFn_get l
  rw [w]

theorem Aligned.words (a : Aligned X D) (s : Selection P.R) (l : Word) (hl : SepA (tests l)) :
    Tiny fun i N => corr0 X (s.p i) (s.c N) l - corrA P.R (s.p i) (s.c N) l :=
  ((a.late hl).select s.hp s.hc).small

/-- The label to be inserted can depend on the cutoff. -/
theorem Aligned.head (a : Aligned X D) {v : ℕ → ℕ → Label} (hv : Moving v)
    (f : Test) (l : Word) (hf : SepA (f :: tests l)) :
    Vanish fun i N =>
      corr0 X i N ((v i N, f) :: l) - corrA P.R i N ((v i N, f) :: l) := by
  let U : Fin (l.length + 1) → ℕ → ℕ → Label :=
    Fin.cons v fun j _ _ => (l.get j).1
  let g : Fin (l.length + 1) → Test := Fin.cons f fun j => (l.get j).2
  have e : List.ofFn g = f :: tests l := by
    rw [List.ofFn_succ]
    simp only [g, Fin.cons_zero, Fin.cons_succ]
    conv_rhs => rw [tests, ← List.ofFn_get l, List.map_ofFn]
    rfl
  have hU : ∀ j, Moving (U j) := by
    intro j
    refine Fin.cases ?_ (fun b => ?_) j
    · simpa only [U, Fin.cons_zero] using hv
    · simp only [U, Fin.cons_succ]
      exact Moving.fixed _
  have key := a.tuple U hU (show SepA (List.ofFn g) by rwa [e])
  refine key.congr (Eventually.of_forall fun i => Eventually.of_forall fun N => ?_)
  have w : BoundsSplit.word (fun j => U j i N) g = (v i N, f) :: l := by
    rw [BoundsSplit.word, List.ofFn_succ]
    simp only [U, g, Fin.cons_zero, Fin.cons_succ]
    exact congrArg (List.cons _) (List.ofFn_get l)
  rw [w]

#print axioms MassLift.Aligned
#print axioms MassLift.apart_ofFn
#print axioms MassLift.Aligned.field
#print axioms MassLift.Aligned.tuple
#print axioms MassLift.Aligned.late
#print axioms MassLift.Aligned.words
#print axioms MassLift.Aligned.head

end MassLift
end
