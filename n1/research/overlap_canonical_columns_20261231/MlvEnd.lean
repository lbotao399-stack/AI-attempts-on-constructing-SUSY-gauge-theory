import MlvLevel

/-!
# Both original mean-field leaves from the local comparisons, with no four-point assumption
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace MeanScaling

open SmoothProfiles LevelReadings VacuumTestsFree LocalVacuumTests
open SectorMoments (Width Counts)
open Function
variable {S : Schwinger} {G : Points} {o : Ops}
variable {n m : ℕ} {w : Window} {r : ℝ} {a : Levels n} {P : Fin m → Probe w}

theorem mean : MeanClaim := by
  intro P E pt der rf h
  have z := native_level pt der rf h
  exact ⟨z,freeLimit_of_level pt der rf z⟩

theorem select_mean (h : LocalMean S o) : Mean S o := by
  intro n
  obtain ⟨a,R,J,O,w,d,op,ne,inc,k,t⟩ := h n
  obtain ⟨m,P,_,l,b⟩ := bounded_free op ne inc d k
  exact ⟨a,m,w,P,referenceForm R J P,b,fun i j => tendsto_finset_sum Finset.univ
    (fun v _ => t i j (P v) (l v))⟩

theorem mean_only (h : LocalLimits S o) : LocalMean S o := by
  intro n
  obtain ⟨a,R,J,O,w,d,op,ne,inc,k,t⟩ := h n
  exact ⟨a,R,J,O,w,d,op,ne,inc,k,fun i j f hf => (t i j f hf).1⟩

theorem local_mean : LocalMeanClaim := by
  intro P E pt der rf h
  exact mean pt der rf fun s => select_mean (h s)

#print axioms MeanScaling.mean
#print axioms MeanScaling.select_mean
#print axioms MeanScaling.mean_only
#print axioms MeanScaling.local_mean
end MeanScaling
