import BareGraph

/-!
# A countable union of compact images for each scalar reading
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}

theorem closed_frame (n k : ℕ) : IsClosed {d : GraphData n k | inGraph d} := by
  have p (i : Fin (2*k)) : Continuous (fun d : GraphData n k => d.2.1 i) :=
    (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  have q (i : Fin (2*k)) : Continuous (fun d : GraphData n k => d.2.2 i) :=
    (continuous_apply _).comp (continuous_snd.comp continuous_snd)
  have h (u : Fields n) : Continuous (fun d : GraphData n k => onArray d.1 u) :=
    continuous_array continuous_fst continuous_const
  simp only [inGraph,Set.setOf_and,Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((p i).inner (p j)) continuous_const
  · exact isClosed_iInter fun i => isClosed_eq (p _) ((continuous_partner _).comp (p _))
  · exact isClosed_iInter fun i => isClosed_eq (continuous_array continuous_fst (q i)) (p i)
  · exact isClosed_iInter fun u => isClosed_eq (continuous_finset_sum _ fun i _ =>
      ((p i).inner (h u)).smul (p i)) (h u)

theorem closed_image {X Y : Type} [TopologicalSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set X} (a : IsClosed s) {F : X → Y} (b : Continuous F) :
    MeasurableSet (F '' s) := by
  obtain ⟨K,h,e⟩ := IsSigmaCompact.image b
    (isSigmaCompact_iff_sigmaCompactSpace.mpr a.sigmaCompactSpace)
  rw [←e]
  exact MeasurableSet.iUnion fun i => (h i).isClosed.measurableSet

def observed (k : ℕ) (F : State n → ℝ) (S : Set ℝ) : Set (Entries n) :=
  Prod.fst '' ({d : GraphData n k | inGraph d} ∩
    (fun d => F (filled (List.ofFn d.2.1))) ⁻¹' S)

theorem observed_borel (k : ℕ) {F : State n → ℝ} (c : Continuous F)
    {S : Set ℝ} (s : IsClosed S) : MeasurableSet (observed k F S) := by
  have base (Y : Type) [TopologicalSpace Y] [SigmaCompactSpace Y] :
      SigmaCompactSpace (Entries n × (Fin (2*k) → Y) × (Fin (2*k) → Y)) := by
    infer_instance
  letI : SigmaCompactSpace (GraphData n k) := base (Fields n)
  exact closed_image ((closed_frame n k).inter (s.preimage
    (c.comp ((continuous_filled _).comp (continuous_fst.comp continuous_snd))))) continuous_fst

theorem observed_iff (k : ℕ) (F : State n → ℝ) (S : Set ℝ) (M : Entries n) :
    M ∈ observed k F S ↔ ∃ y : Roster (LinearMap.range (onArray M)) k, F y.ket ∈ S := by
  constructor
  · rintro ⟨⟨A,v,w⟩,⟨h,e⟩,rfl⟩
    obtain ⟨y,rfl⟩ := (graph_roster A v).mp ⟨w,h⟩
    exact ⟨y,e⟩
  rintro ⟨y,e⟩
  obtain ⟨w,h⟩ := (graph_roster M y.v).mpr ⟨y,rfl⟩
  exact ⟨(M,y.v,w),⟨h,e⟩,rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.closed_frame
#print axioms XuGap.MagneticGrid.closed_image
#print axioms XuGap.MagneticGrid.observed_borel
#print axioms XuGap.MagneticGrid.observed_iff
