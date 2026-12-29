import FluxCharges
import ChargeFormDomain

/-!
# The graph closures of the measured rows themselves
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

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {v : W →ₗ[ℂ] D} {A B : W →ₗ[ℂ] H}

variable (R : FluxReadings g e v) (h : wordGraph s v)

def readingGraph (v : W →ₗ[ℂ] D) (A : W →ₗ[ℂ] H) : Set (H × H) :=
  closure (range fun w => ((v w:H),A w))

include h in
theorem reading_graph (T : Ops D) (a : ∀ w, (T.act (v w):H) = A w)
    (k : ∀ (x : D) (p : ℕ → W),
      Tendsto (fun n => (v (p n):H)) atTop (𝓝 (x:H)) →
      Tendsto (fun n => (s.energy (v (p n)):H)) atTop (𝓝 (s.energy x:H)) →
      Tendsto (fun n => A (p n)) atTop (𝓝 (T.act x:H))) :
    readingGraph v A = (T.unbounded.closure.graph : Set (H × H)) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (T.closed s.dense).1
    rintro _ ⟨w,rfl⟩
    dsimp only
    rw [← a w]
    exact LinearPMap.le_graph_of_le T.unbounded.le_closure (T.unbounded.mem_graph (v w))
  rw [← (T.closable s.dense).graph_closure_eq_closure_graph]
  change closure (T.unbounded.graph : Set (H × H)) ⊆ _
  rw [T.graph]
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨x,rfl⟩
  obtain ⟨p,c,d⟩ := h x
  exact mem_closure_of_tendsto (c.prodMk_nhds (k x p c d))
    (Eventually.of_forall fun n => ⟨p n,rfl⟩)

theorem reading_Q (i : Fin 2) :
    readingGraph v (R.Q i) =
      ((measuredQ R h i).unbounded.closure.graph : Set (H × H)) := by
  apply reading_graph h _ (measured_action R h i)
  intro x p c d
  exact flux_limit h (flux_norm R i).1 (R.pair i) c d

theorem reading_bar (i : Fin 2) :
    readingGraph v (R.bar i) =
      ((measuredQ R h i).unbounded.closure.adjoint.graph : Set (H × H)) := by
  have t : reducesEnergy s (measuredQ R h i) := Q_energy (wordCharges R h) i
  rw [maximal_dagger t]
  apply reading_graph h _ (measured_reflection R h i)
  intro x p c d
  have eq : (measuredQ R h i).dagger.act =
      fluxAction h (flux_norm R i).2 (flux_norm R i).1 (flux_reverse (R.pair i))
        (time_reverse (flux_clock R i)) :=
    (measuredQ R h i).pair.unique (flux_pair_action h _ _ (R.pair i) (flux_clock R i))
  rw [eq]
  exact flux_limit h (flux_norm R i).2 (flux_reverse (R.pair i)) c d

#print axioms XuGap.EnergyUnits.reading_graph
#print axioms XuGap.EnergyUnits.reading_Q
#print axioms XuGap.EnergyUnits.reading_bar

end EnergyUnits
end XuGap
