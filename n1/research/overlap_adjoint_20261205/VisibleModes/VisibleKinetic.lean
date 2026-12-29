import VisibleModes.VisibleHeight

/-! Exact energy of a column of the uncut half-overlap and the
support property of the strict cut. -/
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
theorem visible_kinetic (x : Test s.reference.slots) :
    rowPower (overlap U *ᵥ x) =
      ∑ t ∈ heights R U, t * rowPower (conjugated x ᵥ* atom U t) := by
  have e : conjugated (conjugated x ᵥ* star (overlap U)) = overlap U *ᵥ x := by
    rw [conjugate_row_mul,star_star,conjugated_twice]
  rw [← e,rowPower_conj]
  apply Complex.ofReal_injective
  rw [row_gram,star_star,singular_left hu]
  have d : singularGram U = ∑ t ∈ heights R U, (t:ℂ) • atom U t := by
    simp only [← (atom_fibre hu _).left, ← Finset.sum_mul, (heights_resolve R hu).2, one_mul]
  rw [d,row_mul_sum,row_sum_metric]
  simp only [row_scale_right,rowMetric_smul,Complex.ofReal_sum,Complex.ofReal_mul,
    rowPower_inner,row_atom_pair hu]

include hu in
theorem visible_outside (b t : ℝ) (hb : A*b ≤ Real.sqrt t) :
    atom U t * visible_cut s U b = 0 := by
  rw [visible_cut,Finset.mul_sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  have h := (Finset.mem_filter.mp hq).2
  exact (atom_fibre hu t).disjoint (atom_fibre hu q) (fun e => (not_lt_of_ge hb) (e ▸ h))

include hu in
theorem visible_zero (b t : ℝ) (hb : A*b ≤ Real.sqrt t) (x : Test s.reference.slots)
    (hx : x ∈ LinearMap.range (visible_cut s U b).mulVecLin) :
    conjugated x ᵥ* atom U t = 0 := by
  have e : atom U t *ᵥ x = 0 := by
    obtain ⟨y,rfl⟩ := hx
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,visible_outside s U hu b t hb,
      Matrix.zero_mulVec]
  rw [← conjugated_twice (conjugated x ᵥ* atom U t),conjugate_row_mul,atom_adjoint hu,
    conjugated_twice,e]
  funext i
  exact map_zero (starRingEnd ℂ)

#print axioms XuGap.visible_kinetic
#print axioms XuGap.visible_outside
#print axioms XuGap.visible_zero
end XuGap
