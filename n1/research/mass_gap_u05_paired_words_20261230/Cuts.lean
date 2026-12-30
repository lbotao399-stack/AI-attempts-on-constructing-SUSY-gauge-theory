import PairedWords.Strict

/-! Index subwords by deletion choices so repeated equal labels remain distinct. Both orientations use the same choices. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
open scoped ComplexConjugate

def weight (z : Mark → ℂ) (l : Word) : ℂ := (l.map fun p => -z p).prod

def chain {A : Type} [Ring A] (b : Bool) (X : Mark → A) (w : Word) : A :=
  if b then (w.map X).reverse.prod else (w.map X).prod

def subtract {A : Type} [Ring A] [Algebra ℂ A] (X : Mark → A) (z : Mark → ℂ) (p : Mark) :=
  X p - z p • (1:A)

structure Cuts (w : Word) where
  count : ℕ
  keep : Fin count → Word
  omitList : Fin count → Word
  kept : ∀ j, (keep j).Sublist w
  dropped : ∀ j, (omitList j).Sublist w
  expand : ∀ {A : Type} [Ring A] [Algebra ℂ A] (b : Bool) (X : Mark → A) (z : Mark → ℂ),
    chain b (subtract X z) w =
      ∑ j, weight z (omitList j) • chain b X (keep j)

theorem weight_cons (z : Mark → ℂ) (p : Mark) (w : Word) :
    weight z (p::w) = -z p * weight z w := rfl

theorem forward_cons {A : Type} [Ring A] (X : Mark → A) (p : Mark) (w : Word) :
    chain false X (p::w) = X p * chain false X w := rfl

theorem backward_cons {A : Type} [Ring A] (X : Mark → A) (p : Mark) (w : Word) :
    chain true X (p::w) = chain true X w * X p := by
  simp [chain]

#print axioms PairedWords.weight
#print axioms PairedWords.chain
#print axioms PairedWords.subtract
#print axioms PairedWords.Cuts
#print axioms PairedWords.weight_cons
#print axioms PairedWords.forward_cons
#print axioms PairedWords.backward_cons

end PairedWords
end
