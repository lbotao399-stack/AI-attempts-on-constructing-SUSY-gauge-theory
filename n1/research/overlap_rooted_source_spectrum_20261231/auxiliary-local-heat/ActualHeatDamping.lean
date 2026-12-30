import ActualRegularHeatRows

/-! Genuine actual heat damping matrix T_u=e^{-2u|H|} and the two
projected tensors in Heat §1 D_u. Both have the same physical admitted
Wilson H and owner occupied projection. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat
open Paper Matrix NormedSpace YM.CF YM.CF.Lat
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+} (cut:Paper.Lattice N) (U:Paper.GaugeField N)

def damping (u:ℝ) : FieldOp N := exp ((-2*u:ℝ)•actualAbs cut U)
def plusDamping (u:ℝ) : FieldOp N := actualPi cut U*damping cut U u
def minusDamping (u:ℝ) : FieldOp N := actualQ cut U*damping cut U u
def Prefactor : ℝ := 1+PiCost

theorem Prefactor_ge_one : 1≤Prefactor := by unfold Prefactor; linarith [PiCost_nonneg]

theorem damping_exp_row (h:Regular U) {u:ℝ} (hu:0≤u) :
    RowBound sigma (Real.exp (2*u*AbsCost)) (damping cut U u) := by
  unfold damping
  have hr:=row_smul (Abs_row_bound cut U h) (-2*u)
  rw [abs_of_nonpos (by linarith),show -(-2*u)=2*u by ring] at hr
  exact row_exp sigma_pos.le (by positivity [AbsCost_nonneg]) hr

theorem plus_exp_row (h:Regular U) {u:ℝ} (hu:0≤u) :
    RowBound sigma (Prefactor*Real.exp (2*u*AbsCost)) (plusDamping cut U u) := by
  have hh:=row_product sigma_pos.le (Real.exp_nonneg _) (Pi_row_bound cut U h) (damping_exp_row cut U h hu)
  intro p
  exact (hh p).trans (mul_le_mul_of_nonneg_right (by unfold Prefactor; linarith) (Real.exp_nonneg _))

theorem minus_exp_row (h:Regular U) {u:ℝ} (hu:0≤u) :
    RowBound sigma (Prefactor*Real.exp (2*u*AbsCost)) (minusDamping cut U u) :=
  row_product sigma_pos.le (Real.exp_nonneg _) (Q_row_bound cut U h) (damping_exp_row cut U h hu)

theorem damping_exp_row_pref (h:Regular U) {u:ℝ} (hu:0≤u) :
    RowBound sigma (Prefactor*Real.exp (2*u*AbsCost)) (damping cut U u) := by
  intro p
  exact (damping_exp_row cut U h hu p).trans (le_mul_of_one_le_left (Real.exp_nonneg _) Prefactor_ge_one)

variable {m:Type*} [Fintype m] [DecidableEq m] [Nonempty m]

theorem spectral_exp (V:UNI m) (d:m→ℝ) :
    exp (spectral V d)=spectral V (fun i=>Real.exp (d i)) := by
  letI : NormedAlgebra ℚ (Op m) := NormedAlgebra.restrictScalars ℚ ℝ (Op m)
  have hc : Continuous (twist V : Op m→Op m) := by
    change Continuous (fun A:Op m=>twist V A)
    simp_rw [twist_formula]
    fun_prop
  unfold spectral
  rw [←NormedSpace.map_exp (twist V) hc,Matrix.exp_diagonal,Pi.exp_def]
  congr 1
  congr 1
  funext i
  rw [←Complex.exp_eq_exp_ℂ,←Complex.ofReal_exp]

theorem spectral_norm_le (V:UNI m) (d:m→ℝ) {B:ℝ} (hB:0≤B) (h:∀ i,|d i|≤B) :
    ‖spectral V d‖≤B := by
  rw [spectral,twist_norm,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  simpa [Complex.norm_real,Real.norm_eq_abs] using h i

variable {V:UNI (Component N)} {d:Component N→ℝ}
variable (he:actualH cut U=spectral V d)
include he in
theorem actualAbs_spectral (h:Regular U) :
    actualAbs cut U=spectral V (fun i=>|d i|) := by
  have hs : Safe (spectral V d) := he ▸ actual_safe cut U h
  unfold actualAbs
  rw [he,polarity_spectral V d hs,spectral_mul]
  congr 1
  funext i
  simp only [Pi.mul_apply,signRoles]
  by_cases hi:0<d i
  · simp [hi,abs_of_pos hi]
  · simp [hi,abs_of_nonpos (le_of_not_gt hi)]

include he in
theorem actualPi_spectral (h:Regular U) :
    actualPi cut U=spectral V (occ d) := by
  have hs : Safe (spectral V d) := he ▸ actual_safe cut U h
  unfold actualPi
  rw [he,projector_spectral V d hs]

include he in
theorem damping_spectral (h:Regular U) (u:ℝ) :
    damping cut U u=spectral V (fun i=>Real.exp (-2*u*|d i|)) := by
  unfold damping
  rw [actualAbs_spectral cut U he h,spectral_smul,spectral_exp]
  rfl

include he in
theorem plus_spectral (h:Regular U) (u:ℝ) :
    plusDamping cut U u=spectral V (fun i=>occ d i*Real.exp (-2*u*|d i|)) := by
  unfold plusDamping
  rw [actualPi_spectral cut U he h,damping_spectral cut U he h,spectral_mul]
  rfl

include he in
theorem minus_spectral (h:Regular U) (u:ℝ) :
    minusDamping cut U u=spectral V (fun i=>(1-occ d i)*Real.exp (-2*u*|d i|)) := by
  unfold minusDamping actualQ
  rw [actualPi_spectral cut U he h,damping_spectral cut U he h,←spectral_one V,spectral_sub,spectral_mul]
  rfl

include he in
theorem spectral_gap (h:Regular U) (i:Component N) : (1/2:ℝ)≤|d i| := by
  have hh := (actual_safe cut U h).eig_lower he i
  nlinarith [sq_abs (d i),abs_nonneg (d i)]

include he in
theorem spectral_decay (h:Regular U) {u:ℝ} (hu:0≤u) (i:Component N) :
    Real.exp (-2*u*|d i|)≤Real.exp (-u) := by
  apply Real.exp_le_exp.mpr
  have hgap:=spectral_gap cut U he h i
  nlinarith [mul_le_mul_of_nonneg_left hgap hu]

include he in
theorem all_spectral_damping (h:Regular U) {u:ℝ} (hu:0≤u) :
    ‖damping cut U u‖≤Real.exp (-u) ∧ ‖plusDamping cut U u‖≤Real.exp (-u) ∧
      ‖minusDamping cut U u‖≤Real.exp (-u) := by
  constructor
  · rw [damping_spectral cut U he h]
    exact spectral_norm_le _ _ (Real.exp_nonneg _) (fun i=>by
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact spectral_decay cut U he h hu i)
  constructor
  · rw [plus_spectral cut U he h]
    apply spectral_norm_le _ _ (Real.exp_nonneg _)
    intro i
    unfold occ
    split_ifs
    · rw [one_mul,abs_of_nonneg (Real.exp_nonneg _)]
      exact spectral_decay cut U he h hu i
    · simp [Real.exp_nonneg]
  · rw [minus_spectral cut U he h]
    apply spectral_norm_le _ _ (Real.exp_nonneg _)
    intro i
    unfold occ
    split_ifs
    · simp [Real.exp_nonneg]
    · rw [sub_zero,one_mul,abs_of_nonneg (Real.exp_nonneg _)]
      exact spectral_decay cut U he h hu i

theorem actual_damping_spectral_bound (h:Regular U) {u:ℝ} (hu:0≤u) :
    ‖damping cut U u‖≤Real.exp (-u) ∧ ‖plusDamping cut U u‖≤Real.exp (-u) ∧
      ‖minusDamping cut U u‖≤Real.exp (-u) := by
  obtain ⟨V,d,he⟩:=spectral_exists (actualH cut U) (actual_safe cut U h).self
  exact all_spectral_damping cut U he h hu

theorem all_damping_hermitian (h:Regular U) (u:ℝ) :
    IsSelfAdjoint (damping cut U u) ∧ IsSelfAdjoint (plusDamping cut U u) ∧
      IsSelfAdjoint (minusDamping cut U u) := by
  obtain ⟨V,d,he⟩:=spectral_exists (actualH cut U) (actual_safe cut U h).self
  rw [damping_spectral cut U he h,plus_spectral cut U he h,minus_spectral cut U he h]
  exact ⟨spectral_adjoint _ _,spectral_adjoint _ _,spectral_adjoint _ _⟩

#print axioms damping_exp_row
#print axioms plus_exp_row
#print axioms minus_exp_row
#print axioms actualAbs_spectral
#print axioms actualPi_spectral
#print axioms damping_spectral
#print axioms actual_damping_spectral_bound
#print axioms all_damping_hermitian
end Step18Aux.LocalHeat
