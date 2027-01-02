import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Exp
import OriginalActualFlaggedCorrectionExclusion851
import OriginalActualFlaggedCorrectionRegroup851

/-! Original §12.2 exact complex regular log and flagged restoration
on a finite ordered connected-cluster truncation of ACTUAL integrated
Lemma 11.1 labels. Stable label IDs are the literal local records;
repeated vertices remain separate ordered positions. Exclusion of
a connected log coefficient is once per intersection with the UNION
of selected flagged supports, independent of count of flagged hits. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
variable {Site Label:Type*}[DecidableEq Site][Fintype Label][DecidableEq Label]

/-- Actual integrated local label record, after same-law component
integral. Label identity belongs to the finite outer actual label
roster, not equality of these numerical records. -/
structure ActualIntegratedGasRecord where
  X:Finset Site
  D:Finset Site
  value:ℂ

variable (Γ:Label→ActualIntegratedGasRecord (Site:=Site))
abbrev ActualRegularGasLabel:={l:Label // (Γ l).D=∅}

-- Ordered finite truncation: repeat labels in DIFFERENT positions.
/-- k is actual tuple length, truncated at H; length0 contributes
zero to the connected logarithm. -/
abbrev ActualRegularOrderedTuple (H:ℕ):=
  Σ k:Fin (H+1),Fin k.val→ActualRegularGasLabel Γ

def actualRegularTupleSupport {H:ℕ}(a:ActualRegularOrderedTuple Γ H):Finset Site:=
  Finset.univ.biUnion (fun i=>(Γ (a.2 i).1).X)

/-- Actual incompatibility edges between numbered positions, each
undirected edge represented by its increasing pair once. -/
def actualRegularTupleEdges {H:ℕ}(a:ActualRegularOrderedTuple Γ H):
    Finset (Fin a.1.val×Fin a.1.val):=by
  classical
  exact Finset.univ.filter (fun e=>e.1<e.2 ∧ ¬Disjoint
    (Γ (a.2 e.1).1).X (Γ (a.2 e.2).1).X)

/-- Actual chosen spanning subgraph on numbered occurrences. -/
def actualTupleEdgeGraph {k:ℕ}(E:Finset (Fin k×Fin k))
    (hE:∀e∈E,e.1<e.2):SimpleGraph (Fin k) where
  Adj i j:=(i,j)∈E∨(j,i)∈E
  symm:=⟨fun _ _ h=>h.elim Or.inr Or.inl⟩
  loopless:=⟨fun i h=>by
    rcases h with h|h <;> exact (lt_irrefl i) (hE _ h)⟩

/-- Connected Ursell coefficient of the original literal tuple,
all spanning connected subgraphs counted with sign (-1)^|E|. -/
def actualRegularTupleUrsell {H:ℕ}(a:ActualRegularOrderedTuple Γ H):ℤ:=by
  classical
  exact ∑E:(actualRegularTupleEdges Γ a).powerset,
    if (actualTupleEdgeGraph E.1 (fun e he=>
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp E.2) he)).2.1)).Preconnected
    then (-1:ℤ)^E.1.card else 0

def actualRegularTupleLogCoeff {H:ℕ}(a:ActualRegularOrderedTuple Γ H):ℂ:=
  if a.1.val=0 then 0 else
    (actualRegularTupleUrsell Γ a:ℂ)/(a.1.val.factorial:ℂ)*
      ∏i:Fin a.1.val,(Γ (a.2 i).1).value

section Exclusion
variable {F R:Type*}[Fintype F][Fintype R]

/-- The exact original real combinatorics also operates on complex
coefficients, no absolute-value substitution in the density. -/
theorem actualComplexOmittedLogPartition (B:F→Finset Site)(C:R→Finset Site)(a:R→ℂ):
    (∑r:R,a r)=(∑r∈retainedLabels B C,a r)+(∑r∈excludedLabels B C,a r):=by
  classical
  have hd:Disjoint (retainedLabels B C) (excludedLabels B C):=by
    apply Finset.disjoint_left.mpr
    intro r hr he
    have hh:∀f,Disjoint (B f) (C r):=(Finset.mem_filter.mp hr).2
    obtain ⟨f,hf⟩:=(Finset.mem_filter.mp he).2
    exact hf (hh f)
  have hu:retainedLabels B C∪excludedLabels B C=Finset.univ:=by
    ext r
    simp only [Finset.mem_union,retainedLabels,excludedLabels,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    by_cases h:∀f,Disjoint (B f) (C r)
    · exact Or.inl h
    · exact Or.inr (not_forall.mp h)
  rw [←Finset.sum_union hd,hu]

theorem actualComplexRetainedExponential (B:F→Finset Site)(C:R→Finset Site)(a:R→ℂ):
    Complex.exp (∑r∈retainedLabels B C,a r)=
      Complex.exp (∑r:R,a r)*Complex.exp (-(∑r∈excludedLabels B C,a r)):=by
  rw [←Complex.exp_add,actualComplexOmittedLogPartition B C a]
  congr 1
  ring

theorem actualComplexOmittedExponentialFactor (B:F→Finset Site)(C:R→Finset Site)(a:R→ℂ):
    Complex.exp (-(∑r∈excludedLabels B C,a r))=
      ∏r∈excludedLabels B C,Complex.exp (-a r):=by
  rw [←Finset.sum_neg_distrib,Complex.exp_sum]

end Exclusion

/-- Literal selected flagged family is a finite subset of actual
integrated labels, not all flagged labels or independent copies. -/
def actualSelectedFlaggedRoster (F:Finset Label):Finset Label:=
  F.filter (fun l=>(Γ l).D≠∅)

/-- Exact finite retained regular connected exponential in the original
fixed selected flagged family. The omitted set is the actual ordered
cluster tuple union-hit, correction sign −aα. The same correction is
expanded later into copies; its outer factorial is once by strict
actualCorrectionFactorialOnce, not part of tuple n!. -/
theorem actualComplexConnectedFlaggedRestore (H:ℕ)(F:Finset Label):
    Complex.exp (∑a∈retainedLabels
      (fun f:actualSelectedFlaggedRoster Γ F=>(Γ f.1).X)
      (actualRegularTupleSupport Γ (H:=H)),actualRegularTupleLogCoeff Γ a)=
      Complex.exp (∑a:ActualRegularOrderedTuple Γ H,actualRegularTupleLogCoeff Γ a) *
      (∏a∈excludedLabels
        (fun f:actualSelectedFlaggedRoster Γ F=>(Γ f.1).X)
        (actualRegularTupleSupport Γ (H:=H)),Complex.exp (-actualRegularTupleLogCoeff Γ a)):=by
  rw [actualComplexRetainedExponential,actualComplexOmittedExponentialFactor]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualComplexConnectedFlaggedRestore
