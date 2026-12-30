import MassLift.Admissible
import MassLift.Lists

/-! The diagonal converges on every prescribed ordered list, with no change in arity. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.CommonOS
open LatticeGap.Xi (Auxiliary SepA SepP tests IterLim corrA)
variable {P : Programme} {X : Auxiliary P} {k : ℕ}

theorem from_array (F : ℕ → ℕ → LatticeGap.Xi.Word Label → ℂ)
    {p c : ℕ → ℕ} {U : Set Point} {R : Set (Point × Point)}
    (h : Taken (wordArray F) p c U R)
    (l : LatticeGap.Xi.Word Label)
    (hl : GoodRegion U R (supported (fun j : Fin l.length => (l.get j).2))) :
    ∃ z, IterLim (fun i N => F (p i) (c N) l) z := by
  have a := h _ (fun j : Fin l.length => (l.get j).1) (fun j => (l.get j).2) hl
  have e : (fun j : Fin l.length => ((l.get j).1,(l.get j).2)) = l.get := rfl
  simp only [wordArray, e, List.ofFn_get] at a
  obtain ⟨g,hg,z,hz⟩ := a
  exact ⟨z,g,hg,hz⟩

theorem as_tests (l : LatticeGap.Xi.Word Label) :
    List.ofFn (fun j : Fin l.length => (l.get j).2) = tests l := by
  exact (List.map_ofFn (f := l.get) (g := Prod.snd)).symm.trans
    (congrArg (List.map Prod.snd) (List.ofFn_get l))

theorem ordinary_limit {p c : ℕ → ℕ}
    (h : Taken (wordArray (corrA P.R)) p c Set.univ ordinaryRelation)
    (l : LatticeGap.Xi.Word Label) (hl : SepA (tests l)) :
    ∃ z, IterLim (fun i N => corrA P.R (p i) (c N) l) z :=
  from_array _ h l ((ordinary_region _).1 (by rw [as_tests]; exact hl))

theorem torus_limit {p c : ℕ → ℕ}
    (h : Taken (wordArray X.corr) p c (window X.d) (torusRelation X.d))
    (l : LatticeGap.Xi.Word Label) (hl : SepP X.d (tests l)) :
    ∃ z, IterLim (fun i N => X.corr (p i) (c N) l) z :=
  from_array _ h l ((torus_region X.d_pos _).1 (by rw [as_tests]; exact hl))

#print axioms MassLift.from_array
#print axioms MassLift.as_tests
#print axioms MassLift.ordinary_limit
#print axioms MassLift.torus_limit

end MassLift
end
