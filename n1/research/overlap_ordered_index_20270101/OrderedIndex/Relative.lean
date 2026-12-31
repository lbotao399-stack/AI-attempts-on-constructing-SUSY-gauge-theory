import OrderedIndex.Integrand
import OrderedIndex.Remainders
import OrderedIndex.Escape

/-! A signed comparison in original vacuum units. It is equivalent to the charge-two test without assuming the estimate for any other renormalization map. -/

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

def raw (o : Ordered.Fields P) (i N : ℕ) (w : Word) :=
  ∫ U, joint o.R0 i N w U ∂linkMeasure (P.tr.size i N)

def unitZ (P : Programme) (i N : ℕ) : ℝ :=
  ‖denominator (n := P.tr.size i N) (P.tr.β i N) 0‖

theorem unit_pos (P : Programme) (i N : ℕ) : 0 < unitZ P i N :=
  norm_pos_iff.mpr (Ordered.vac_zero P i N)

theorem bound_iff (o : Ordered.Fields P) (i N : ℕ) (w : Word) (ε : ℝ) :
    ‖residual o.R0 i N w‖ < ε ↔ ‖raw o i N w‖ < ε * unitZ P i N := by
  rw [combine,norm_div]
  exact div_lt_iff₀ (unit_pos P i N)

def Relative (o : Ordered.Fields P) (G : Set Label) : Prop :=
  ∀ (s : Selection P.R) (k : ℕ), 2 ≤ k → ∀ (V : Fin k → Label) (f : Fin k → GoT.Test)
    (z : Fin k → ℂ), Sp f → Pure G z V → (∏ j, z j) = -1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ‖raw o (s.p i) (s.c N) (packet V f)‖ < ε * unitZ P (s.p i) (s.c N)

theorem relative_iff : Relative o G ↔ ChargeTwo P G (zeroWords o) := by
  rw [exact_test]
  constructor
  · intro a s k hk V f z hf h hz ε he
    filter_upwards [a s k hk V f z hf h hz ε he] with i t
    filter_upwards [t] with N b
    exact (bound_iff o _ _ (packet V f) ε).mpr b
  · intro a s k hk V f z hf h hz ε he
    filter_upwards [a s k hk V f z hf h hz ε he] with i t
    filter_upwards [t] with N b
    exact (bound_iff o _ _ (packet V f) ε).mp b

theorem Relative.matched (m : Late o.R0 G) :
    Relative o G ↔ ChargeTwo P G (remainder o.R0) :=
  relative_iff.trans (criterion m)

theorem Relative.of_escape (m : Late o.R0 G) (e : Escape P.tr) : Relative o G :=
  relative_iff.mpr (OrderedIndex.of_escape m e)

end OrderedIndex

#print axioms OrderedIndex.unit_pos
#print axioms OrderedIndex.bound_iff
#print axioms OrderedIndex.relative_iff
#print axioms OrderedIndex.Relative.matched
#print axioms OrderedIndex.Relative.of_escape
