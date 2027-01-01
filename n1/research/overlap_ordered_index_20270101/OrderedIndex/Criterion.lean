import OrderedIndex.Late
import LatticeCharacter.Ordered

/-! The exact restriction on the actual selected histories. No diagonal choice of period and cutoff is needed. -/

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

theorem along (m : Late o.R0 G) (s : Selection P.R)
    (hf : Sp f) (h : Pure G z V) (hz : (∏ j, z j) = -1) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      zeroWords o (s.p i) (s.c N) (packet V f) =
      remainder o.R0 (s.p i) (s.c N) (packet V f) :=
  (s.hp.tendsto_atTop.eventually (eventually_equal m hf h hz)).mono
    fun _ hi => s.hc.tendsto_atTop.eventually hi

theorem criterion (m : Late o.R0 G) :
    ChargeTwo P G (zeroWords o) ↔ ChargeTwo P G (remainder o.R0) := by
  constructor
  · intro a s k hk V f z hf h hz
    exact (tiny_iff (along m s hf h hz)).mp (a s k hk V f z hf h hz)
  · intro a s k hk V f z hf h hz
    exact (tiny_iff (along m s hf h hz)).mpr (a s k hk V f z hf h hz)

def OnSupport (tr : Trajectory) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop, divisible tr i N

theorem of_support (m : Late o.R0 G) (q : OnSupport P.tr) :
    ChargeTwo P G (zeroWords o) := by
  apply (criterion m).mpr
  intro s k hk V f z hf h hz ε he
  filter_upwards [s.hp.tendsto_atTop.eventually q] with i hi
  filter_upwards [s.hc.tendsto_atTop.eventually hi] with N hn
  rw [remainder, bad_zero hn, norm_zero]
  exact he

end OrderedIndex

#print axioms OrderedIndex.along
#print axioms OrderedIndex.criterion
#print axioms OrderedIndex.of_support
