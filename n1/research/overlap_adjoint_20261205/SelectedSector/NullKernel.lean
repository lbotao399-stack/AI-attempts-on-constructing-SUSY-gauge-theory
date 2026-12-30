import SelectedSector.BoostOrbit
import SelectedSector.SquareGraph
import SelectedSector.RealRank

/-! Kernel rigidity and simultaneous rank four precede any positive
mass bound. Every excited smooth vector separates the real charges. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]
variable {ι : Type} [CompleteSpace H] [TopologicalSpace.SeparableSpace L]
    (Z : ContinuumSector S L ι) {u : WeylPair} (hu : u ≠ 0)

include hu in
theorem null_ground {x : H} (h : ((hermitian Z u).closure S.resolution.dense).Rel x 0) :
    S.cut 0 x = x := by
  have h0 : ((hermitian Z u).closure S.resolution.dense).Rel 0 0 := by
    simpa only [map_zero,Submodule.coe_zero] using
      (hermitian Z u).closure_act S.resolution.dense 0
  have hr (m : ℕ) : S.rayMoment m u x = 0 := by
    have he := (square_graph Z u x 0).mp ⟨0,h,h0⟩ (Nat.cast_nonneg m)
    rw [map_zero,smul_eq_zero] at he
    exact he.resolve_left (by norm_num)
  obtain ⟨n,hn,hp⟩ := ray_plane S x hu hr
  exact plane_ground Z.action hn x hp

include hu in
theorem kernel_without_gap (x : H) :
    ((hermitian Z u).closure S.resolution.dense).Rel x 0 ↔
      x ∈ Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) := by
  constructor
  · intro h
    have hx := null_ground Z hu h
    rw [S.vacuum_projection Z.fields.vacuum Z.fields.normalized Z.ground Z.unique] at hx
    exact Submodule.mem_span_singleton.mpr ⟨_,hx⟩
  · intro h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    have ha := (hermitian Z u).closure_act S.resolution.dense (c • Z.fields.vacuum)
    rwa [map_smul,vacuum_charge,smul_zero,Submodule.coe_zero,Submodule.coe_smul] at ha

theorem separates_excited (v : S.resolution.smooth) (hv : S.cut 0 v ≠ v) :
    Function.Injective (realEvaluation Z v) := by
  intro a b h
  by_contra hd
  have he : (hermitian Z (a-b)).act v = 0 := by
    rw [real_difference,LinearMap.sub_apply,sub_eq_zero]
    exact h
  have hg := (hermitian Z (a-b)).closure_act S.resolution.dense v
  rw [he,Submodule.coe_zero] at hg
  exact hv (null_ground Z (sub_ne_zero.mpr hd) hg)

theorem rank_excited (v : S.resolution.smooth) (hv : S.cut 0 v ≠ v) :
    Module.finrank ℝ (LinearMap.range (realEvaluation Z v)) = 4 := by
  rw [LinearMap.finrank_range_of_inj (separates_excited Z v hv)]
  simp [WeylPair,Module.finrank_pi,Module.finrank_pi_fintype,Complex.finrank_real_complex]

#print axioms XuGap.SelectedSector.null_ground
#print axioms XuGap.SelectedSector.kernel_without_gap
#print axioms XuGap.SelectedSector.separates_excited
#print axioms XuGap.SelectedSector.rank_excited
end XuGap.SelectedSector
