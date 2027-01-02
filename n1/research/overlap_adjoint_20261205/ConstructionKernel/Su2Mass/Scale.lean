import Su2Mass.Data

/-! One temporary mass for the entire exterior coefficient array. The only integrals in this choice are the two original finite vacuum integrals at zero and one, before any source is specified. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

theorem mesh_one (r : FixedRegulator) : 1 ≤ (r.geometry.n:ℝ) := by
  exact_mod_cast le_trans (by decide : 1 ≤ 2) r.geometry.lower

theorem temporary_bounds (r : FixedRegulator) :
    0 < temporaryMass r ∧
    temporaryMass r ≤ 1 / (r.geometry.n:ℝ)^r.geometry.n ∧
    temporaryMass r / r.spacing ≤ 1 / (r.geometry.n:ℝ)^r.geometry.n ∧
    2^slotCount r.geometry.n * massPrice r * temporaryMass r ≤
      1 / (r.geometry.n:ℝ)^r.geometry.n := by
  let V := (r.geometry.n:ℝ)^r.geometry.n
  let e := 2^slotCount r.geometry.n * massPrice r
  have hV : 0 < V := zero_lt_one.trans_le (one_le_pow₀ (mesh_one r))
  have ha := r.spacing_pos
  have h₀ : 0 ≤ e := mul_nonneg (by positivity) (price_nonnegative r)
  have he : 0 < 1 + e := by positivity
  change 0 < min 1 r.spacing / (V * (1+e)) ∧
    min 1 r.spacing / (V * (1+e)) ≤ 1/V ∧
    min 1 r.spacing / (V * (1+e)) / r.spacing ≤ 1/V ∧
    e * (min 1 r.spacing / (V * (1+e))) ≤ 1/V
  have hle : min 1 r.spacing / (V * (1+e)) ≤ min 1 r.spacing / V :=
    div_le_div_of_nonneg_left (le_min zero_le_one ha.le) hV
      (le_mul_of_one_le_right hV.le (le_add_of_nonneg_right h₀))
  refine ⟨div_pos (lt_min one_pos ha) (mul_pos hV he),
    hle.trans (div_le_div_of_nonneg_right (min_le_left _ _) hV.le),?_,?_⟩
  · apply (div_le_div_of_nonneg_right hle ha.le).trans
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_one ha).mpr (min_le_right _ _)) hV.le
  rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos hV he) hV,one_mul,mul_comm V]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right h₀ (min_le_left _ _)).trans
    (le_add_of_nonneg_left zero_le_one)) hV.le

theorem temporary_interval (r : FixedRegulator) : temporaryMass r ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(temporary_bounds r).1.le, (temporary_bounds r).2.1.trans
    (div_le_self zero_le_one (one_le_pow₀ (mesh_one r)))⟩

def temporaryStage (r : FixedRegulator) : ActualU1ResidualStage where
  reference := r
  rho := temporaryMass r / r.spacing
  rho_nonneg := div_nonneg (temporary_interval r).1 r.spacing_pos.le
  mass_le_one := by
    rw [mul_div_cancel₀ _ r.spacing_pos.ne']
    exact (temporary_interval r).2

theorem temporary_stage (r : FixedRegulator) :
    (temporaryStage r).reference = r ∧ (temporaryStage r).mass = temporaryMass r ∧
    (temporaryStage r).rho = temporaryMass r / r.spacing ∧ 0 < (temporaryStage r).rho :=
  ⟨rfl, mul_div_cancel₀ _ r.spacing_pos.ne',rfl,div_pos (temporary_bounds r).1 r.spacing_pos⟩

end XuGap.Su2Construction
end
