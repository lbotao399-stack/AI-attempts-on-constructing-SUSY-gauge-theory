import OrderedIndex.Finite

/-! Fixed separated tests fit inside the period and have disjoint stencils at all sufficiently fine cutoffs. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords LatticeGap.Xi
namespace OrderedIndex

variable {tr : Trajectory} {R : Renormalization tr} {k : ℕ}
    {G : Set Label} {V : Fin k → Label} {z : Fin k → ℂ} {f : Fin k → GoT.Test}

def Late (R : Renormalization tr) (G : Set Label) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop, Matched R i N G

theorem Aligned.late (h : Aligned R) (G : Set Label) : Late R G :=
  Eventually.of_forall fun i => Eventually.of_forall fun N => h.matched i N G

theorem eventually_equal (m : Late R G) (hf : Sp f) (h : Pure G z V) (hz : (∏ j, z j) = -1) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      corrAO (atZero R) i N (packet V f) = remainder R i N (packet V f) := by
  obtain ⟨d,hc⟩ := word_dimension (packet V f)
  have e : SepA (tests (packet V f)) := (sepA_tests (fun j => (V j, f j))).mpr hf
  obtain ⟨δ,hd,_,hp,hi⟩ := sepA_inside tr e 1 one_pos
  filter_upwards [hi,m] with i hw hm
  filter_upwards [eventually_small tr d hd,hm] with N hs hN
  exact finite_test hN h hz hd hw hp hs hc

theorem tiny_iff {A B : ℕ → ℕ → ℂ}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, A i N = B i N) : Tiny A ↔ Tiny B := by
  constructor
  · intro a ε he
    filter_upwards [h,a ε he] with i hi ha
    filter_upwards [hi,ha] with N e g
    rwa [← e]
  · intro b ε he
    filter_upwards [h,b ε he] with i hi hb
    filter_upwards [hi,hb] with N e g
    rwa [e]

end OrderedIndex

#print axioms OrderedIndex.Aligned.late
#print axioms OrderedIndex.eventually_equal
#print axioms OrderedIndex.tiny_iff
