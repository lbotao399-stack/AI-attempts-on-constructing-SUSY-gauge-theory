import FdHeatCommute
import FdHeatGain
import FdHeatTotal

/-!
# Simultaneous approximation for all energy powers by one sequence of positive words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

def energyGraph (T : Theory) (u : T.U.smooth) : ℕ → T.H :=
  fun k => (T.U.energy k u : T.H)

theorem graph_closure (B : T.U.BorelCalculus) (W : Submodule ℂ T.H)
    (d : Dense (W : Set T.H)) (s : SemigroupStable T B W) (v : T.U.smooth) :
    energyGraph T v ∈ closure
      (energyGraph T '' (W.comap T.U.smooth.subtype : Set T.U.smooth)) := by
  have g : Tendsto (fun t : ℝ => fun k => B.read (heat t) (energyGraph T v k))
      (𝓝[>] 0) (𝓝 (energyGraph T v)) := tendsto_pi_nhds.mpr fun k => boundary B _
  refine isClosed_closure.mem_of_tendsto g ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have c : Continuous (fun u : T.H => energyGraph T (warm B ht u)) :=
    continuous_pi fun k => heat_continuous B k ht
  have m : MapsTo (fun u : T.H => energyGraph T (warm B ht u)) (W : Set T.H)
      (energyGraph T '' (W.comap T.U.smooth.subtype : Set T.U.smooth)) := by
    intro u hu
    exact ⟨warm B ht u,s t ht u hu,rfl⟩
  have j : (fun k => B.read (heat t) (energyGraph T v k)) = energyGraph T (warm B ht v) := by
    funext k
    rw [energyGraph,energyGraph,heat_energy]
    rfl
  rw [j]
  exact m.closure c (d v)

theorem positive_graph (B : T.U.BorelCalculus) (W : Submodule ℂ T.H)
    (d : Dense (W : Set T.H)) (s : SemigroupStable T B W) :
    Core T (W.comap T.U.smooth.subtype) := by
  intro v
  obtain ⟨y,a,b⟩ := mem_closure_iff_seq_limit.mp (graph_closure B W d s v)
  choose u m e using a
  refine ⟨u,m,fun k => ?_⟩
  have r := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pi_nhds.mp b k)
  refine r.congr' (Eventually.of_forall fun n => ?_)
  change ‖y n k - energyGraph T v k‖ = ‖(T.U.energy k (v - u n) : T.H)‖
  rw [← e n,map_sub,Submodule.coe_sub,norm_sub_rev]
  rfl

#print axioms FieldReconstruction.energyGraph
#print axioms FieldReconstruction.graph_closure
#print axioms FieldReconstruction.positive_graph
end FieldReconstruction
