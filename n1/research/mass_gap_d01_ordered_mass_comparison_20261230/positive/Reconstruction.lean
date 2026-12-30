import PositiveMass.Bounds

/-! Convergent selections are in bijection. They read precisely the original reconstruction. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}

def keep (R : Renormalization tr) (L : Selection R → Mixture) : Programme :=
  ⟨tr,R,L⟩

def rebuild (u : Uniform (Xi.corrA R) (Xi.corrA S)) (L : Selection S → Mixture) : Programme :=
  keep R (fun s => L (selections u.corr s))

theorem selection_clauses (u : Uniform (Xi.corrA R) (Xi.corrA S))
    (L : Selection S → Mixture) (A : Schwinger → Mixture → Prop) :
    (∀ s, A s.S ((rebuild u L).limit s)) ↔ (∀ s, A s.S ((keep S L).limit s)) :=
  ⟨fun h s => h ((selections u.corr).symm s),fun h s => h (selections u.corr s)⟩

theorem tie (u : Uniform (Xi.corrA R) (Xi.corrA S))
    (L : Selection S → Mixture) :
    (rebuild u L).Tie ↔ (keep S L).Tie := by
  let e := selections u.corr
  exact ⟨fun h => ⟨fun s => h.euclidean (e.symm s),fun s => h.continues (e.symm s),
    fun s => h.onto (e.symm s),fun s => h.dim (e.symm s)⟩,
    fun h => ⟨fun s => h.euclidean (e s),fun s => h.continues (e s),
      fun s => h.onto (e s),fun s => h.dim (e s)⟩⟩

theorem reconstruction (u : Uniform (Xi.corrA R) (Xi.corrA S))
    (L : Selection S → Mixture) :
    (rebuild u L).VacuumNonzero ∧
    ((rebuild u L).UniformBounds ↔ (keep S L).UniformBounds) ∧
    ((rebuild u L).Tie ↔ (keep S L).Tie) ∧
    ((rebuild u L).NullFields ↔ (keep S L).NullFields) ∧
    ((rebuild u L).VacuumEnergyZero ↔ (keep S L).VacuumEnergyZero) ∧
    ((rebuild u L).XiNonzero ↔ (keep S L).XiNonzero) ∧
    ((rebuild u L).FieldsInSectors ↔ (keep S L).FieldsInSectors) := by
  let e := selections u.corr
  refine ⟨LatticeMap.vacuumNonzero _,(bounds_iff u).1,tie u L,?_,?_,?_,?_⟩
  all_goals exact ⟨fun h s => h (e.symm s),fun h s => h (e s)⟩

#print axioms PositiveMass.keep
#print axioms PositiveMass.rebuild
#print axioms PositiveMass.selection_clauses
#print axioms PositiveMass.tie
#print axioms PositiveMass.reconstruction

end PositiveMass
end
