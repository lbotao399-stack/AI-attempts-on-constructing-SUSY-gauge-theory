import OrderedIndex.Rejected
import OrderedIndex.Criterion

/-! An exact integrated test on the original coefficients. The comparison list can always be formed, without imposing any physical hypothesis on its products. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
namespace OrderedIndex

variable {P : Programme} {o : Ordered.Fields P} {G : Set Label}
    {k : ℕ} {V : Fin k → Label} {z : Fin k → ℂ} {f : Fin k → GoT.Test}

theorem reduce {tr : Trajectory} (R : Renormalization tr)
    (hf : Sp f) (h : Pure G z V) (hz : (∏ j, z j) = -1) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      corrAO (atZero R) i N (packet V f) = residual R i N (packet V f) := by
  obtain ⟨d,hc⟩ := word_dimension (packet V f)
  have e : SepA (tests (packet V f)) := (sepA_tests (fun j => (V j, f j))).mpr hf
  obtain ⟨δ,hd,_,hp,hi⟩ := sepA_inside tr e 1 one_pos
  filter_upwards [hi] with i hw
  filter_upwards [eventually_small tr d hd] with N hs
  have hm := (aligned_project R).matched i N G
  rw [residual, leakage_eq, ← finite_test hm h hz hd hw hp hs hc,
    original_means R hd hw hp hs hc, original_means (projectMap R) hd hw hp hs hc,
    sub_add_cancel]

theorem along_any (o : Ordered.Fields P) (s : Selection P.R)
    (hf : Sp f) (h : Pure G z V) (hz : (∏ j, z j) = -1) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      zeroWords o (s.p i) (s.c N) (packet V f) =
      residual o.R0 (s.p i) (s.c N) (packet V f) :=
  (s.hp.tendsto_atTop.eventually (reduce o.R0 hf h hz)).mono
    fun _ hi => s.hc.tendsto_atTop.eventually hi

theorem exact_test :
    ChargeTwo P G (zeroWords o) ↔ ChargeTwo P G (residual o.R0) := by
  constructor
  · intro a s k hk V f z hf h hz
    exact (tiny_iff (along_any o s hf h hz)).mp (a s k hk V f z hf h hz)
  · intro a s k hk V f z hf h hz
    exact (tiny_iff (along_any o s hf h hz)).mpr (a s k hk V f z hf h hz)

end OrderedIndex

#print axioms OrderedIndex.reduce
#print axioms OrderedIndex.along_any
#print axioms OrderedIndex.exact_test
