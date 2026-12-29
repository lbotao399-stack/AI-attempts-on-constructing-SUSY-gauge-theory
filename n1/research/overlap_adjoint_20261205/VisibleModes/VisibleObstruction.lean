import VisibleModes.VisibleGauge

/-! Reapply the rank bound after forgetting the entire draw that
produced the lists. No source roster is needed on the second draw. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable (s : ActualU1ResidualStage)
local notation "R" => s.reference
local notation "A" => s.reference.spacing
variable {n : ℕ} {J : Type}

theorem visible_intersection {I : Type} [Fintype I] (E : Matrix I I ℂ)
    (B : Matrix J I ℂ) : E.rank ≤ B.rank +
      finrank ℂ (LinearMap.range E.mulVecLin ⊓ LinearMap.ker B.mulVecLin :
        Submodule ℂ (I → ℂ)) := by
  let V := LinearMap.range E.mulVecLin
  let W := LinearMap.ker B.mulVecLin
  have a := Submodule.finrank_sup_add_finrank_inf_eq V W
  have b := Submodule.finrank_le (V ⊔ W)
  have c := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  change B.rank + finrank ℂ W = _ at c
  change finrank ℂ V ≤ B.rank + finrank ℂ (V ⊓ W : Submodule ℂ (I → ℂ))
  omega

theorem visible_bare_witness {b : ℝ} (U : s.reference.gaugeConfig)
    (h : U ∈ visible_many s b n) (B : Matrix J s.reference.slots ℂ)
    {j : ℕ} (hj : 0 < j) (hr : B.rank + j ≤ n) :
    j ≤ finrank ℂ (LinearMap.range (visible_cut s U b).mulVecLin ⊓
      LinearMap.ker B.mulVecLin : Submodule ℂ (s.reference.slots → ℂ)) ∧
    ∃ v : Test s.reference.slots, v ≠ 0 ∧ rowPower v = 1 ∧ B *ᵥ v = 0 ∧
      rowPower (overlap U *ᵥ v) < (A*b)^2 ∧
      ∀ c : ℝ, b ≤ c → visible_cut s U c *ᵥ v = v := by
  change n ≤ (visible_cut s U b).rank at h
  have a := Nat.le_of_add_le_add_left (hr.trans (h.trans (visible_intersection _ B)))
  have hu : gaugeDensity s.reference.beta U ≠ 0 := by
    intro he
    rw [visible_cut,off_heights R he,Finset.filter_empty,Finset.sum_empty,Matrix.rank_zero] at h
    omega
  let W := LinearMap.range (visible_cut s U b).mulVecLin ⊓ LinearMap.ker B.mulVecLin
  have ne : W ≠ ⊥ := by
    intro hz
    change j ≤ finrank ℂ W at a
    rw [hz,finrank_bot] at a
    omega
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨z,nz,u⟩ := unit_scale nx
  have hw := W.smul_mem z hx
  have nv := smul_ne_zero nz nx
  have ev : rowPower (z • x) = 1 := by
    apply Complex.ofReal_injective
    rw [rowPower_inner,u,Complex.ofReal_one]
  have p := visible_strict s U hu b _ hw.1 nv
  rw [ev,mul_one] at p
  exact ⟨a,z • x,nv,ev,hw.2,p,fun _ hc => visible_all_cuts s U hu _ hw.1 hc⟩

theorem visible_bare_singular [Fintype J] {b c : ℝ} (hc : b ≤ c)
    (U : s.reference.gaugeConfig) (h : U ∈ visible_many s b n)
    (B : Matrix J s.reference.slots ℂ) (hr : B.rank < n)
    (G : Matrix s.reference.slots J ℂ) :
    visible_det (visible_cut s U c) B G = 0 := by
  obtain ⟨_,v,nv,_,hb,_,he⟩ := visible_bare_witness s U h B Nat.zero_lt_one hr
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,nv,?_⟩
  rw [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,he c hc,
    visible_factor s B _ v (he c hc) hb G,sub_self,add_zero]

#print axioms XuGap.visible_intersection
#print axioms XuGap.visible_bare_witness
#print axioms XuGap.visible_bare_singular
end XuGap
