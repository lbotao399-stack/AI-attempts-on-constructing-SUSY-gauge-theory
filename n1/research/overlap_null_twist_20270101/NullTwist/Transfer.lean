import NullTwist.Contact
import NullTwist.Vanishing

/-! Transport the null class of the plain fields into the ordered one with all spectators in the range of the chosen map. The converse uses existence of the ordinary iterated limits. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable {tr : Trajectory} {R : Renormalization (massless tr)}
    {S : Renormalization tr} {V : Label}

theorem update_labels {k : ℕ} {α β : Type*} (p : α → β) (w : Fin k → α)
    (j : Fin k) (x : α) :
    (fun l => p (update w j x l)) = update (fun l => p (w l)) j (p x) := by
  funext l
  by_cases e : l = j
  · subst l; simp only [update_self]
  · simp only [update_of_ne e]

theorem linked.into_ordered (h : linked R S)
    (v : fam R V ∈ OneMap.null (massless tr) (LinearMap.range (fam R))) :
    fam S V ∈ radical tr (LinearMap.range (fam S)) := by
  intro k f F j hf a
  choose W e using (show ∀ l, ∃ w, fam S w = F l from a)
  have r := v.2 k (fun l => fam R (update W j V l)) f j
    (fun l => ⟨_,rfl⟩) hf (congrArg (fam R) (update_self j V W))
  simp only [corr_fam] at r
  have t := (h.test_iff (update W j V) hf).mp (by simpa using tiny_of_iterLim r)
  rw [update_labels (fam S),show (fun l => fam S (W l)) = F from funext e] at t
  exact t

def limits (R : Renormalization (massless tr)) : Prop :=
  ∀ k (W : Fin k → Label) (f : Fin k → GoT.Test), Sp f →
    ∃ c, IterLim (fun i N => R.corr i N W f) c

theorem linked.into_plain (h : linked R S) (l : limits (tr := tr) R)
    (v : fam S V ∈ radical tr (LinearMap.range (fam S))) :
    fam R V ∈ OneMap.null (massless tr) (LinearMap.range (fam R)) := by
  refine ⟨⟨V,rfl⟩,?_⟩
  intro k F f j a hf e
  choose W p using (show ∀ j, ∃ w, fam R w = F j from a)
  have t := test tr _ v j (show Sp f from hf)
    (show ∀ m, fam S (W m) ∈ LinearMap.range (fam S) from fun m => ⟨_,rfl⟩)
  rw [← update_labels (fam S)] at t
  have z := (h.test_iff _ hf).mpr t
  obtain ⟨c,hc⟩ := l k (update W j V) f hf
  have q := iterLim_of_tiny z hc
  have w : (fun l => fam R (update W j V l)) = F := by
    rw [update_labels (fam R),show (fun l => fam R (W l)) = F from funext p, ← e,update_eq_self]
  rw [← w]
  simp only [corr_fam]
  exact q

end NullTwist

#print axioms NullTwist.update_labels
#print axioms NullTwist.linked.into_ordered
#print axioms NullTwist.linked.into_plain
