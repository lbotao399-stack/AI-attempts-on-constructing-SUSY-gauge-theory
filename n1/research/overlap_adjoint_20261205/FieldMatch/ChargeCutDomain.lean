import ChargeCutGraph

/-!
# The graph and domain criteria with no assumed bounded extension
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

theorem cut_graph {A : Ops D} (a : reducesEnergy s A) (x y : H) :
    (x,y) ∈ A.unbounded.closure.graph ↔
    ∀ n : ℕ, (A.act (s.cut.core (Nat.cast_nonneg n) x) : H) = s.P n y := by
  constructor
  · intro h n
    have b : A.Preserves (s.P n) (s.P n) := A.preserves_of_core fun v =>
      ⟨s.cut.core (Nat.cast_nonneg n) v,rfl,(a n (Nat.cast_nonneg n) v).symm⟩
    rw [← A.closedGraph_eq s.dense] at h
    have c := b (x,y) h
    rw [A.closedGraph_eq s.dense] at c
    exact A.unbounded.closure.mem_graph_snd_inj
      (LinearPMap.le_graph_of_le A.unbounded.le_closure
        (A.unbounded.mem_graph (s.cut.core (Nat.cast_nonneg n) x))) c rfl
  intro h
  refine (A.closed s.dense).1.mem_of_tendsto ((s.exhaust x).prodMk_nhds (s.exhaust y)) ?_
  filter_upwards with n
  rw [← h n]
  exact LinearPMap.le_graph_of_le A.unbounded.le_closure
    (A.unbounded.mem_graph (s.cut.core (Nat.cast_nonneg n) x))

theorem cut_limit {A : Ops D} (a : reducesEnergy s A) (x y : H) :
    (x,y) ∈ A.unbounded.closure.graph ↔
    Tendsto (fun n : ℕ => (A.act (s.cut.core (Nat.cast_nonneg n) x) : H)) atTop (𝓝 y) := by
  constructor
  · intro h
    exact (s.exhaust y).congr' (Eventually.of_forall fun n => ((cut_graph a x y).mp h n).symm)
  intro h
  exact (A.closed s.dense).1.mem_of_tendsto ((s.exhaust x).prodMk_nhds h)
    (Eventually.of_forall fun n => LinearPMap.le_graph_of_le A.unbounded.le_closure
      (A.unbounded.mem_graph (s.cut.core (Nat.cast_nonneg n) x)))

theorem cut_cauchy {A : Ops D} (a : reducesEnergy s A) (x : H) :
    x ∈ A.unbounded.closure.domain ↔
    CauchySeq (fun n : ℕ => (A.act (s.cut.core (Nat.cast_nonneg n) x) : H)) := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨y,h⟩
    exact ((cut_limit a x y).mp h).cauchySeq
  intro h
  obtain ⟨y,k⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨y,(cut_limit a x y).mpr k⟩

theorem cut_self {A : Ops D} (a : reducesEnergy s A) (h : A.dagger = A) :
    IsSelfAdjoint A.unbounded.closure := by
  change A.unbounded.closure.adjoint = A.unbounded.closure
  rw [maximal_dagger a,h]

theorem reduce_product {A B : Ops D} (a : reducesEnergy s A) (b : reducesEnergy s B) :
    reducesEnergy s (A*B) := by
  intro r h v
  change s.P r (A.act (B.act v)) = (A.act (B.act (s.cut.core h v)) : H)
  rw [a,show s.cut.core h (B.act v) = B.act (s.cut.core h v) from Subtype.ext (b r h v)]

#print axioms XuGap.EnergyUnits.cut_graph
#print axioms XuGap.EnergyUnits.cut_limit
#print axioms XuGap.EnergyUnits.cut_cauchy
#print axioms XuGap.EnergyUnits.cut_self
#print axioms XuGap.EnergyUnits.reduce_product

end EnergyUnits
end XuGap
