import ActualHeatDamping

/-! Balance exact spectral damping against weighted exponential growth.
A positive reduced spatial rate remains, uniformly in actual volume.
Only regular fixed-gauge matrices are covered; derivatives, repairs,
marked-source fits and exceptional flags are not claimed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat
open Paper Matrix YM.CF
open scoped BigOperators Matrix.Norms.L2Operator
variable {N:ℕ+}

def dampRate : ℝ := sigma/(4*AbsCost+2)
def localRate : ℝ := dampRate/2
def localCost : ℝ := Prefactor*volumeCost localRate

theorem dampRate_pos : 0<dampRate := by
  unfold dampRate
  have h:=AbsCost_nonneg
  exact div_pos sigma_pos (by linarith)

theorem localRate_pos : 0<localRate := half_pos dampRate_pos

theorem localCost_nonneg : 0≤localCost := by
  unfold localCost
  exact mul_nonneg (zero_le_one.trans Prefactor_ge_one) (volumeCost_nonneg _)

/-- Scalar two-region interpolation avoids appealing to an unproved
weighted norm spectral theorem. The actual reduced decay exponent
is strictly positive (possibly very conservative). -/
theorem interpolate_point {u r z:ℝ} (_hu:0≤u) (_hr:0≤r)
    (hSpec:z≤Real.exp (-u))
    (hLocal:z≤Prefactor*Real.exp (2*u*AbsCost)*Real.exp (-sigma*r)) :
    z≤Prefactor*Real.exp (-u/2)*Real.exp (-dampRate*r) := by
  have hB:=AbsCost_nonneg
  have hD:0<4*AbsCost+2 := by linarith
  have he : (4*AbsCost+2)*(dampRate*r)=sigma*r := by
    unfold dampRate
    field_simp
  have hC : 0≤Prefactor := zero_le_one.trans Prefactor_ge_one
  rw [mul_assoc,←Real.exp_add]
  by_cases hs:sigma*r≤(2*AbsCost+1)*u
  · have hμ:dampRate*r≤u/2 := by
      apply le_of_mul_le_mul_left _ hD
      rw [he]
      nlinarith
    apply hSpec.trans
    calc
      Real.exp (-u)≤Real.exp (-u/2+ -dampRate*r) := by
        apply Real.exp_le_exp.mpr
        linarith
      _≤_ := le_mul_of_one_le_left (Real.exp_nonneg _) Prefactor_ge_one
  · have hμ:u/2≤dampRate*r := by
      apply le_of_mul_le_mul_left _ hD
      rw [he]
      nlinarith
    apply hLocal.trans
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    have hD' : 0≤4*AbsCost+1 := by linarith
    have h := mul_le_mul_of_nonneg_left hμ hD'
    nlinarith

theorem actual_damping_point_bound (cut:Paper.Lattice N) (U:Paper.GaugeField N) (h:Regular U)
    {u:ℝ} (hu:0≤u) (p q:Component N) :
    let R := Prefactor*Real.exp (-u/2)*Real.exp (-dampRate*dist p q)
    ‖damping cut U u p q‖≤R ∧ ‖plusDamping cut U u p q‖≤R ∧ ‖minusDamping cut U u p q‖≤R := by
  dsimp only
  have hs := actual_damping_spectral_bound cut U h hu
  constructor
  · exact interpolate_point hu (by positivity)
      ((norm_entry _ _ _).trans hs.1) (row_entry (damping_exp_row_pref cut U h hu) p q)
  constructor
  · exact interpolate_point hu (by positivity)
      ((norm_entry _ _ _).trans hs.2.1) (row_entry (plus_exp_row cut U h hu) p q)
  · exact interpolate_point hu (by positivity)
      ((norm_entry _ _ _).trans hs.2.2) (row_entry (minus_exp_row cut U h hu) p q)

/-- The key actual local supplier: all three matrices have a common
volume-independent weighted ℓ¹ row bound, decaying in heat time. -/
theorem actual_damping_weighted_rows (cut:Paper.Lattice N) (U:Paper.GaugeField N) (h:Regular U)
    {u:ℝ} (hu:0≤u) :
    RowBound localRate (localCost*Real.exp (-u/2)) (damping cut U u) ∧
    RowBound localRate (localCost*Real.exp (-u/2)) (plusDamping cut U u) ∧
    RowBound localRate (localCost*Real.exp (-u/2)) (minusDamping cut U u) := by
  have hN:0≤Prefactor*Real.exp (-u/2) := mul_nonneg (zero_le_one.trans Prefactor_ge_one) (Real.exp_nonneg _)
  have eq : localRate+localRate=dampRate := by unfold localRate; ring
  have ec : Prefactor*Real.exp (-u/2)*volumeCost localRate=localCost*Real.exp (-u/2) := by
    unfold localCost; ring
  constructor
  · rw [←ec]
    apply row_decay_volume localRate_pos hN
    intro p q
    rw [eq]
    exact (actual_damping_point_bound cut U h hu p q).1
  constructor
  · rw [←ec]
    apply row_decay_volume localRate_pos hN
    intro p q
    rw [eq]
    exact (actual_damping_point_bound cut U h hu p q).2.1
  · rw [←ec]
    apply row_decay_volume localRate_pos hN
    intro p q
    rw [eq]
    exact (actual_damping_point_bound cut U h hu p q).2.2

def ColBound (s C:ℝ) (A:FieldOp N) : Prop :=
  ∀ p,∑ q,weight s p q*‖A q p‖≤C

theorem row_to_col {s C:ℝ} {A:FieldOp N} (h:RowBound s C A) (ha:IsSelfAdjoint A) :
    ColBound s C A := by
  intro p
  have he : ∀ q,‖A q p‖=‖A p q‖ := by
    intro q
    have hh := congrArg (fun X:FieldOp N=>X p q) ha.star_eq
    rw [Matrix.star_apply] at hh
    rw [←hh,norm_star]
  simpa only [he,rowCost] using h p

theorem actual_damping_weighted_columns (cut:Paper.Lattice N) (U:Paper.GaugeField N) (h:Regular U)
    {u:ℝ} (hu:0≤u) :
    ColBound localRate (localCost*Real.exp (-u/2)) (damping cut U u) ∧
    ColBound localRate (localCost*Real.exp (-u/2)) (plusDamping cut U u) ∧
    ColBound localRate (localCost*Real.exp (-u/2)) (minusDamping cut U u) := by
  have hr:=actual_damping_weighted_rows cut U h hu
  have hh:=all_damping_hermitian cut U h u
  exact ⟨row_to_col hr.1 hh.1,row_to_col hr.2.1 hh.2.1,row_to_col hr.2.2 hh.2.2⟩

#print axioms interpolate_point
#print axioms dampRate_pos
#print axioms actual_damping_point_bound
#print axioms actual_damping_weighted_rows
#print axioms actual_damping_weighted_columns
end Step18Aux.LocalHeat
