import MeshPartition

/-!
# Compact separated enlargements and short lifts in the full covering space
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
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
variable [NeZero n] {m : ℕ} {s t r : ℝ}
open Metric
variable {f g : MagCoord → ℝ}

theorem period_open : IsOpen offPeriods := by
  have e : periods = Set.univ.pi (fun _ : Fin 4 => Set.range (Int.cast : ℤ → ℝ)) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩ i _
      exact ⟨z i,rfl⟩
    intro h
    choose z hz using fun i => h i (Set.mem_univ _)
    exact ⟨z,funext hz⟩
  have c : IsClosed periods := by
    rw [e]
    exact isClosed_set_pi fun _ _ => Int.isClosedEmbedding_coe_real.isClosed_range
  exact c.isOpen_compl.preimage (continuous_fst.sub continuous_snd)

def nearProfile (f : MagCoord → ℝ) :=
  cthickening 1 (Set.Icc (0:MagCoord) 1) ∩ tsupport f

theorem near_compact (f : MagCoord → ℝ) : IsCompact (nearProfile f) :=
  isCompact_Icc.cthickening.inter_right (isClosed_tsupport _)

theorem buffer_exists (h : tsupport f ×ˢ tsupport g ⊆ offPeriods) :
    ∃ δ : ℝ, 0 < δ ∧ cthickening δ (nearProfile f ×ˢ nearProfile g) ⊆ offPeriods :=
  ((near_compact f).prod (near_compact g)).exists_cthickening_subset_open period_open
    (fun _ a => h ⟨a.1.2,a.2.2⟩)

theorem mesh_lift (h : 2 < n) (p : isPeriodic f) (a : meshCell n x y ≠ 0) :
    ∃ u ∈ closedBall x (n:ℝ)⁻¹, f u = f y := by
  obtain ⟨z,b⟩ := mesh_short h a
  refine ⟨shiftedPoint y (-z),?_,p _ _⟩
  rw [mem_closedBall,dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq,shiftedPoint,Pi.neg_apply,Int.cast_neg,
    show y i + -(z i:ℝ) - x i = y i-x i-(z i:ℝ) by ring]
  exact b i

theorem buffer_point {δ : ℝ} (s : (n:ℝ)⁻¹ ≤ 1) (t : (n:ℝ)⁻¹ ≤ δ)
    (u v : FlatSite n) (p : x ∈ closedBall (meshPoint u) (n:ℝ)⁻¹)
    (q : y ∈ closedBall (meshPoint v) (n:ℝ)⁻¹) (a : f x ≠ 0) (b : g y ≠ 0) :
    (meshPoint u,meshPoint v) ∈ cthickening δ (nearProfile f ×ˢ nearProfile g) := by
  have m := mem_closedBall.mp p
  have l := mem_closedBall.mp q
  apply mem_cthickening_of_dist_le _ (x,y)
  · exact ⟨⟨mem_cthickening_of_dist_le _ _ _ _ (mesh_inside u) (m.trans s),
      subset_tsupport _ a⟩,⟨mem_cthickening_of_dist_le _ _ _ _ (mesh_inside v) (l.trans s),
      subset_tsupport _ b⟩⟩
  rw [dist_comm,Prod.dist_eq]
  exact max_le (m.trans t) (l.trans t)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.period_open
#print axioms XuGap.MagneticGrid.near_compact
#print axioms XuGap.MagneticGrid.buffer_exists
#print axioms XuGap.MagneticGrid.mesh_lift
#print axioms XuGap.MagneticGrid.buffer_point
