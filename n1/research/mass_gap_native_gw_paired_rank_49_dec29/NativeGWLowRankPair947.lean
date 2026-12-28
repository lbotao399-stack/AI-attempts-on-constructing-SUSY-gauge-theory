import XuGap.NativeGWLowEnergy947
import XuGap.NativeGWBlockBinding947
import XuGap.NativeGWZeroRank947
namespace XuGap.NativeGWLowRankPair947
noncomputable section
open scoped InnerProductSpace BigOperators
open XuGap.NativeGWActualProjection947 XuGap.NativeGWLowRoster947 XuGap.NativeGWLowEnergy947
open XuGap.NativeGWBlockBinding947 XuGap.NativeGWZeroRank947 XuGap.NativeGWIndex947
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem blockD_symmetric (P F:Submodule ℂ E):(blockD (splitOccupied P F)).IsSymmetric:=by
  intro u v
  rw [blockD_occupied,blockD_occupied,Pᗮ.inner_orthogonalProjection_eq_of_mem_right,
    Pᗮ.inner_orthogonalProjection_eq_of_mem_left,F.inner_orthogonalProjection_left_eq_right]

theorem oppositeBlock_symmetric (P F:Submodule ℂ E):
    (LinearMap.id-blockD (splitOccupied P F):Pᗮ→ₗ[ℂ]Pᗮ).IsSymmetric:=by
  intro u v
  change ⟪u-blockD (splitOccupied P F) u,v⟫_ℂ=⟪u,v-blockD (splitOccupied P F) v⟫_ℂ
  rw [inner_sub_left,inner_sub_right,blockD_symmetric P F u v]

def commonRoster (P F:Submodule ℂ E) (c:ℝ):Finset ℂ:=by
  classical
  exact insert 0 (((eigenSet (blockA (splitOccupied P F)) (blockA_symmetric P F)) ∪
    (eigenSet (LinearMap.id-blockD (splitOccupied P F)) (oppositeBlock_symmetric P F))).filter (fun l=>l.re≤c^2))

theorem commonRoster_zero (P F:Submodule ℂ E) (c:ℝ):0∈commonRoster P F c:=by
  classical
  unfold commonRoster
  exact Finset.mem_insert_self _ _

theorem commonRoster_not_one (P F:Submodule ℂ E) (c:ℝ) (hc:0≤c) (hc1:c<1):(1:ℂ)∉commonRoster P F c:=by
  classical
  intro h
  unfold commonRoster at h
  have hh:((1:ℂ).re≤c^2):=(Finset.mem_filter.mp ((Finset.mem_insert.mp h).resolve_left (by norm_num))).2
  change 1≤c^2 at hh
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hc1.le)]

theorem commonRoster_le (P F:Submodule ℂ E) (c:ℝ) (l:ℂ) (hl:l∈commonRoster P F c):l.re≤c^2:=by
  classical
  unfold commonRoster at hl
  rcases Finset.mem_insert.mp hl with h|h
  · rw [h,Complex.zero_re]; positivity
  · exact (Finset.mem_filter.mp h).2

theorem commonRoster_preferred_cover (P F:Submodule ℂ E) (c:ℝ) (i:Fin (dim P))
    (h:(blockA_symmetric P F).eigenvalues rfl i≤c^2):
    ((blockA_symmetric P F).eigenvalues rfl i:ℂ)∈commonRoster P F c:=by
  classical
  unfold commonRoster
  apply Finset.mem_insert_of_mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (eigenvalue_in_set _ (blockA_symmetric P F) i),by simpa using h⟩

theorem commonRoster_opposite_cover (P F:Submodule ℂ E) (c:ℝ) (i:Fin (dim Pᗮ))
    (h:(oppositeBlock_symmetric P F).eigenvalues rfl i≤c^2):
    ((oppositeBlock_symmetric P F).eigenvalues rfl i:ℂ)∈commonRoster P F c:=by
  classical
  unfold commonRoster
  apply Finset.mem_insert_of_mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (eigenvalue_in_set _ (oppositeBlock_symmetric P F) i),by simpa using h⟩

abbrev preferredLow (P F:Submodule ℂ E) (c:ℝ):Submodule ℂ P:=
  roster (blockA (splitOccupied P F)) (commonRoster P F c)
abbrev oppositeLow (P F:Submodule ℂ E) (c:ℝ):Submodule ℂ Pᗮ:=
  roster (LinearMap.id-blockD (splitOccupied P F)) (commonRoster P F c)

theorem preferredLow_bounds (P F:Submodule ℂ E) (c:ℝ) (hc:0≤c):
    (∀ u∈preferredLow P F c,‖nativeHalf P F (u:E)‖≤c*‖u‖)∧
    (∀ u∈(preferredLow P F c)ᗮ,c*‖u‖≤‖nativeHalf P F (u:E)‖):=by
  have h:=roster_energy_bounds _ (blockA_symmetric P F) (commonRoster P F c) (c^2)
    (fun i hi=>by simpa using commonRoster_le P F c _ hi)
    (fun i hi=>le_of_not_ge (fun h=>hi (commonRoster_preferred_cover P F c i h)))
  constructor
  · intro u hu
    have hh:=h.1 u hu
    rw [blockA_energy] at hh
    have hn:0≤c*‖u‖:=by positivity
    nlinarith [norm_nonneg (nativeHalf P F (u:E))]
  · intro u hu
    have hh:=h.2 u hu
    rw [blockA_energy] at hh
    have hn:0≤c*‖u‖:=by positivity
    nlinarith [norm_nonneg (nativeHalf P F (u:E))]

theorem oppositeLow_bounds (P F:Submodule ℂ E) (c:ℝ) (hc:0≤c):
    (∀ u∈oppositeLow P F c,‖nativeHalf P F (u:E)‖≤c*‖u‖)∧
    (∀ u∈(oppositeLow P F c)ᗮ,c*‖u‖≤‖nativeHalf P F (u:E)‖):=by
  have h:=roster_energy_bounds _ (oppositeBlock_symmetric P F) (commonRoster P F c) (c^2)
    (fun i hi=>by simpa using commonRoster_le P F c _ hi)
    (fun i hi=>le_of_not_ge (fun h=>hi (commonRoster_opposite_cover P F c i h)))
  constructor
  · intro u hu
    have hh:=h.1 u hu
    rw [blockD_complement_energy] at hh
    have hn:0≤c*‖u‖:=by positivity
    nlinarith [norm_nonneg (nativeHalf P F (u:E))]
  · intro u hu
    have hh:=h.2 u hu
    rw [blockD_complement_energy] at hh
    have hn:0≤c*‖u‖:=by positivity
    nlinarith [norm_nonneg (nativeHalf P F (u:E))]

/-- Exact actual low6/2 difference plus a separate opposite
coercive floor yields full preferred four, even without a perturbed
smooth preferred kernel. -/
theorem paired_low_exact_rank (P F:Submodule ℂ E) (c cOpp:ℝ) (hc:0≤c) (hc1:c<1)
    (hcOpp:0<cOpp) (hOpp:∀ u:Pᗮ,cOpp*‖u‖≤‖nativeHalf P F (u:E)‖)
    (p q:ℕ)
    (hp:Module.finrank ℂ (preferredLow P F c)=p)
    (hq:Module.finrank ℂ (oppositeLow P F c)=q):
    Module.finrank ℂ (LinearMap.ker (nativeHalf P F))+q=p:=by
  have h:=actual_low_rank_difference (splitOccupied P F) (splitOccupied_idempotent P F)
    (commonRoster P F c) (commonRoster_zero P F c) (commonRoster_not_one P F c hc hc1)
  have hz:LinearMap.ker (LinearMap.id-blockD (splitOccupied P F):Pᗮ→ₗ[ℂ]Pᗮ)=⊥:=by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have he:=blockD_complement_energy P F u
    rw [hu,inner_zero_right,Complex.zero_re] at he
    have hz:‖nativeHalf P F (u:E)‖=0:=by nlinarith [norm_nonneg (nativeHalf P F (u:E))]
    have hh:=hOpp u
    rw [hz] at hh
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh hcOpp) (norm_nonneg _))
  rw [hz,finrank_bot] at h
  change Module.finrank ℂ (preferredLow P F c)+0=Module.finrank ℂ (oppositeLow P F c)+Module.finrank ℂ (preferredKer P F) at h
  rw [hp,hq] at h
  have hD:Module.finrank ℂ (preferredKer P F)=Module.finrank ℂ (LinearMap.ker (nativeHalf P F)):=
    LinearEquiv.finrank_eq (fullKernelEquiv P F cOpp hcOpp hOpp)
  omega

end
end XuGap.NativeGWLowRankPair947
#print axioms XuGap.NativeGWLowRankPair947.blockD_symmetric
#print axioms XuGap.NativeGWLowRankPair947.oppositeBlock_symmetric
#print axioms XuGap.NativeGWLowRankPair947.commonRoster_zero
#print axioms XuGap.NativeGWLowRankPair947.commonRoster_not_one
#print axioms XuGap.NativeGWLowRankPair947.commonRoster_le
#print axioms XuGap.NativeGWLowRankPair947.commonRoster_preferred_cover
#print axioms XuGap.NativeGWLowRankPair947.commonRoster_opposite_cover
#print axioms XuGap.NativeGWLowRankPair947.preferredLow_bounds
#print axioms XuGap.NativeGWLowRankPair947.oppositeLow_bounds
#print axioms XuGap.NativeGWLowRankPair947.paired_low_exact_rank