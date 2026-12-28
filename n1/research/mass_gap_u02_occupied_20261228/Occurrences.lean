import XuGap.SameLaw

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Ordered occurrences with link-dependent complex tests
-/

variable {r : XuGap.ActualU1FiniteRegulator}

def atLinks (l : List (SourceRow r)) (U : r.gaugeConfig) : List (Test r.slots) :=
  l.map (fun g => g U)

def request (l : List (SourceRow r)) : XuGap.ActualU1FiniteSourceRequest r :=
  ⟨l.length,fun U i => l.get i U⟩

def occurrences (q : XuGap.ActualU1FiniteSourceRequest r) : List (SourceRow r) :=
  List.ofFn (fun j U => q.rows U j)

theorem links_cons (u : SourceRow r) (l : List (SourceRow r)) (U : r.gaugeConfig) :
    atLinks (u::l) U = u U :: atLinks l U := rfl

theorem links_length (l : List (SourceRow r)) (U : r.gaugeConfig) :
    (atLinks l U).length = l.length := by rw [atLinks,List.length_map]

theorem links_request (l : List (SourceRow r)) (U : r.gaugeConfig) :
    letters (atLinks l U) = blade ((request l).rows U) := by
  have s : atLinks l U = List.ofFn (fun i => l.get i U) := by
    simpa only [atLinks,List.map_ofFn,List.ofFn_get,Function.comp_def] using
      List.map_ofFn l.get (fun g : SourceRow r => g U)
  rw [s,letters_blade]
  rfl

theorem all_occurrences (q : XuGap.ActualU1FiniteSourceRequest r) (U : r.gaugeConfig) :
    letters (atLinks (occurrences q) U) = blade (q.rows U) := by
  rw [atLinks,occurrences,List.map_ofFn,letters_blade]
  rfl

theorem request_domain {l : List (SourceRow r)} (t : ∀ f ∈ l, Covered r f) :
    InDomain r (request l) := fun i => t (l.get i) (List.get_mem _ _)

theorem occurrences_domain {q : XuGap.ActualU1FiniteSourceRequest r} (h : InDomain r q) :
    ∀ f ∈ occurrences q, Covered r f := by
  intro f hf
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  exact h i

theorem density_letters (W : Family r) (l : List (SourceRow r)) (U : r.gaugeConfig) :
    density r W (request l) U = W U (letters (atLinks l U)) := by rw [links_request]; rfl

#print axioms XuGap.OriginalMeasure.Occupied.links_cons
#print axioms XuGap.OriginalMeasure.Occupied.links_length
#print axioms XuGap.OriginalMeasure.Occupied.links_request
#print axioms XuGap.OriginalMeasure.Occupied.all_occurrences
#print axioms XuGap.OriginalMeasure.Occupied.request_domain
#print axioms XuGap.OriginalMeasure.Occupied.occurrences_domain
#print axioms XuGap.OriginalMeasure.Occupied.density_letters

end XuGap.OriginalMeasure.Occupied
