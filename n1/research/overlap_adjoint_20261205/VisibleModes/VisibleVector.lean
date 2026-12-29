import VisibleModes.VisibleEvent

/-! A unit column with zero observer output, nonzero source output
and strict massless kinetic bound. The same column lies in every
larger low space and kills every factorization through the observer. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {J : Type} {n : ℕ} (s : ActualU1ResidualStage)
    (U : s.reference.gaugeConfig) (hu : gaugeDensity s.reference.beta U ≠ 0)
    (hr : 0 < s.rho)
    (X : Matrix (Fin n) s.reference.slots ℂ) (B : Matrix J s.reference.slots ℂ)
local notation "R" => s.reference
local notation "A" => s.reference.spacing


include hu in
theorem visible_nested {b c : ℝ} (hc : b ≤ c) :
    visible_cut s U c * visible_cut s U b = visible_cut s U b := by
  unfold visible_cut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h := Finset.mem_filter.mp ht
  have p := h.2.trans_le (mul_le_mul_of_nonneg_left hc s.reference.spacing_pos.le)
  rw [Finset.sum_mul,Finset.sum_eq_single_of_mem t (Finset.mem_filter.mpr ⟨h.1,p⟩),
    (atom_fibre hu t).sq]
  exact fun z _ ne => (atom_fibre hu z).disjoint (atom_fibre hu t) ne

include hu in
theorem visible_all_cuts {b : ℝ} (x : Test s.reference.slots)
    (hx : x ∈ LinearMap.range (visible_cut s U b).mulVecLin) {c : ℝ} (hc : b ≤ c) :
    visible_cut s U c *ᵥ x = x := by
  obtain ⟨z,rfl⟩ := hx
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,visible_nested s U hu hc]

theorem visible_kernel_unit {I : Type} [Fintype I] (Y : Matrix (Fin n) I ℂ)
    (E : Matrix I I ℂ) (F : Matrix J I ℂ) (h : 0 < visible_rank Y E F) :
    ∃ v : Test I, rowPower v = 1 ∧ v ∈ LinearMap.range E.mulVecLin ∧
      F *ᵥ v = 0 ∧ Y *ᵥ v ≠ 0 := by
  let W := LinearMap.range E.mulVecLin ⊓ LinearMap.ker F.mulVecLin
  have a : W.map Y.mulVecLin ≠ ⊥ := by
    intro hz
    change 0 < finrank ℂ (W.map Y.mulVecLin) at h
    rw [hz,finrank_bot] at h
    exact lt_irrefl _ h
  obtain ⟨y,⟨x,hx,rfl⟩,hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot a
  have nx : x ≠ 0 := fun h => hy (by rw [h,map_zero])
  obtain ⟨z,nz,u⟩ := unit_scale nx
  have hw := W.smul_mem z hx
  refine ⟨z • x,?_,hw.1,hw.2,?_⟩
  · apply Complex.ofReal_injective
    rw [rowPower_inner,u,Complex.ofReal_one]
  · rw [Matrix.mulVec_smul]
    exact smul_ne_zero nz hy

include hu in
theorem visible_vector (b : ℝ) (h : 0 < visible_rank X (visible_cut s U b) B) :
    ∃ v : Test s.reference.slots, rowPower v = 1 ∧ B *ᵥ v = 0 ∧ X *ᵥ v ≠ 0 ∧
      rowPower (overlap U *ᵥ v) < (A*b)^2 ∧
      ∀ c : ℝ, b ≤ c → visible_cut s U c *ᵥ v = v := by
  obtain ⟨v,e,he,hb,hx⟩ := visible_kernel_unit X _ B h
  have nv : v ≠ 0 := fun hz => hx (by rw [hz,Matrix.mulVec_zero])
  have p := visible_strict s U hu b v he nv
  rw [e,mul_one] at p
  exact ⟨v,e,hb,hx,p,fun _ hc => visible_all_cuts s U hu v he hc⟩

theorem visible_factor [Fintype J] (E : Op s.reference.geometry.n)
    (v : Test s.reference.slots) (he : E *ᵥ v = v) (hb : B *ᵥ v = 0)
    (G : Matrix s.reference.slots J ℂ) :
    (E * (G * B) * E) *ᵥ v = 0 := by
  rw [← Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hb,
    Matrix.mulVec_zero,Matrix.mulVec_zero]

#print axioms XuGap.visible_nested
#print axioms XuGap.visible_all_cuts
#print axioms XuGap.visible_kernel_unit
#print axioms XuGap.visible_vector
#print axioms XuGap.visible_factor
end XuGap
