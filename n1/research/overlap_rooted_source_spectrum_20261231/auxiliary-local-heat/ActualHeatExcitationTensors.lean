import ActualHeatLocalSuppression
import Paper.Symmetry

/-! Exact two matrices of Heat §1 D_u, including the constant physical
quaternionic pairing and removal adjoint order. This proves uniform
regular-field row/column costs and projected legs, not derivative/flag
or integrated marked-source estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat
open Paper Matrix YM.CF YM.CF.Lat
open scoped BigOperators Matrix.Norms.L2Operator
variable {N:ℕ+}
variable (cut:Paper.Lattice N) (U:Paper.GaugeField N)

def pairingJ : FieldOp N := Paper.onSpin Paper.realForm

theorem pairingJ_entry_le (p q:Component N) : ‖(pairingJ (N:=N)) p q‖≤1 := by
  rcases p with ⟨x,i,a⟩
  rcases q with ⟨y,j,b⟩
  by_cases hxy:x=y
  · by_cases hab:a=b
    · fin_cases i <;> fin_cases j <;> simp [pairingJ,Paper.onSpin,hxy,hab,Paper.realForm]
    · simp [pairingJ,Paper.onSpin,hxy,Matrix.one_apply_ne hab]
  · simp [pairingJ,Paper.onSpin,hxy]

theorem pairingJ_offsite (p q:Component N) (hd:0<dist p q) : (pairingJ (N:=N)) p q=0 := by
  have hh:p.1≠q.1 := by intro he; unfold dist at hd; rw [he] at hd; simp [Paper.distance] at hd
  simp [pairingJ,Paper.onSpin,hh]

theorem pairingJ_row (s:ℝ) : RowBound s 12 (pairingJ (N:=N)) := by
  intro p
  unfold rowCost
  calc
    _≤∑ q:Component N,if dist p q≤0 then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro q _
      by_cases hd:dist p q≤0
      · rw [if_pos hd]
        have hh:dist p q=0:=Nat.eq_zero_of_le_zero hd
        rw [weight,hh,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
        exact pairingJ_entry_le p q
      · simp [hd,pairingJ_offsite p q (lt_of_not_ge hd)]
    _=((ball p 0).card:ℝ) := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      rfl
    _≤_ := by exact_mod_cast (ball_card p 0).trans (by norm_num)

theorem pairingJ_col (s:ℝ) : ColBound s 12 (pairingJ (N:=N)) := by
  intro p
  calc
    _≤∑ q:Component N,if dist p q≤0 then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro q _
      by_cases hd:dist p q≤0
      · rw [if_pos hd]
        have hh:dist p q=0:=Nat.eq_zero_of_le_zero hd
        rw [weight,hh,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
        exact pairingJ_entry_le q p
      · have hd':0<dist q p:=dist_comm p q ▸ (lt_of_not_ge hd : 0<dist p q)
        simp [hd,pairingJ_offsite q p hd']
    _=((ball p 0).card:ℝ) := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      rfl
    _≤_ := by exact_mod_cast (ball_card p 0).trans (by norm_num)

theorem star_row_col {s C:ℝ} {A:FieldOp N} :
    RowBound s C (star A)↔ColBound s C A := by
  constructor <;> intro ha p
  · simpa [rowCost,Matrix.star_apply] using ha p
  · simpa [rowCost,Matrix.star_apply] using ha p

theorem star_col_row {s C:ℝ} {A:FieldOp N} :
    ColBound s C (star A)↔RowBound s C A := by
  rw [←star_row_col,star_star]

theorem col_product {s C M:ℝ} (hs:0≤s) (hC:0≤C) {A B:FieldOp N}
    (ha:ColBound s C A) (hb:ColBound s M B) :
    ColBound s (C*M) (A*B) := by
  rw [←star_row_col,star_mul,mul_comm C M]
  exact row_product hs hC (star_row_col.mpr hb) (star_row_col.mpr ha)

/-- Exact physical creation coefficient and reversal of the positive
occupied removal tensor. No extra independent midpoint/color index. -/
def creationTensor (u:ℝ) : FieldOp N := minusDamping cut U u*pairingJ
def removalTensor (u:ℝ) : FieldOp N := star (plusDamping cut U u*pairingJ)

def tensorCost : ℝ := 12*localCost

theorem actual_excitation_tensor_locality (h:Regular U) {u:ℝ} (hu:0≤u) :
    RowBound localRate (tensorCost*Real.exp (-u/2)) (creationTensor cut U u) ∧
    ColBound localRate (tensorCost*Real.exp (-u/2)) (creationTensor cut U u) ∧
    RowBound localRate (tensorCost*Real.exp (-u/2)) (removalTensor cut U u) ∧
    ColBound localRate (tensorCost*Real.exp (-u/2)) (removalTensor cut U u) := by
  have hr:=actual_damping_weighted_rows cut U h hu
  have hc:=actual_damping_weighted_columns cut U h hu
  have he:localCost*Real.exp (-u/2)*12=tensorCost*Real.exp (-u/2) := by unfold tensorCost; ring
  rw [←he]
  constructor
  · exact row_product localRate_pos.le (by norm_num) hr.2.2 (pairingJ_row _)
  constructor
  · exact col_product localRate_pos.le (mul_nonneg localCost_nonneg (Real.exp_nonneg _)) hc.2.2 (pairingJ_col _)
  constructor
  · exact star_row_col.mpr (col_product localRate_pos.le (mul_nonneg localCost_nonneg (Real.exp_nonneg _)) hc.2.1 (pairingJ_col _))
  · exact star_col_row.mpr (row_product localRate_pos.le (by norm_num) hr.2.1 (pairingJ_row _))

/-- Literal physical occupied projector and constant spin real form
quaternionic intertwining, adapted from owner Symmetry and exact
previous ownerPi_quaternionic algebra on original linked kernel. -/
theorem Pi_quaternionic (h:Regular U) :
    actualPi cut U*pairingJ=pairingJ*(actualPi cut U).map star := by
  have hp : actualPi cut U=
      (1/2:ℝ)•(1-Paper.onSpin Paper.gammaFive)+
        Paper.onSpin Paper.gammaFive*Paper.overlap cut U := by
    unfold actualPi projector Paper.overlap
    rw [Paper.polarity_is (actual_safe cut U h),actualH,Matrix.mul_smul,mul_add,mul_one,
      ←mul_assoc,Paper.spin_mul,Paper.five_sq,Paper.spin_one,one_mul]
    module
  rw [hp]
  unfold pairingJ
  have hsum : ∀ A B : FieldOp N, (A+B).map star=A.map star+B.map star :=
    fun A B=>(starRingEnd ℂ).mapMatrix.map_add A B
  have hsub : ∀ A B : FieldOp N, (A-B).map star=A.map star-B.map star :=
    fun A B=>(starRingEnd ℂ).mapMatrix.map_sub A B
  have hmul : ∀ A B : FieldOp N, (A*B).map star=A.map star*B.map star :=
    fun A B=>(starRingEnd ℂ).mapMatrix.map_mul A B
  have hscalar : ∀ (r:ℝ) (A:FieldOp N), (r•A).map star=r•A.map star := by
    intro r A; ext p q; simp
  have hone : (1:FieldOp N).map star=1 := (starRingEnd ℂ).mapMatrix.map_one
  rw [hsum,hscalar,hsub,hone,hmul,Paper.spin_conj,Paper.five_conj]
  rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,one_mul,mul_one]
  congr 1
  · rw [Paper.spin_mul,Paper.spin_mul,Paper.five_real]
  · rw [mul_assoc,←Paper.overlap_conj cut U h,←mul_assoc (Paper.onSpin Paper.gammaFive),
      ←mul_assoc (Paper.onSpin Paper.realForm),Paper.spin_mul,Paper.spin_mul,Paper.five_real]

theorem Q_quaternionic (h:Regular U) :
    actualQ cut U*pairingJ=pairingJ*(actualQ cut U).map star := by
  unfold actualQ
  rw [show ∀ A B:FieldOp N,(A-B).map star=A.map star-B.map star from
      fun A B=>(starRingEnd ℂ).mapMatrix.map_sub A B,
    show (1:FieldOp N).map star=1 from (starRingEnd ℂ).mapMatrix.map_one]
  rw [sub_mul,mul_sub,one_mul,mul_one,Pi_quaternionic cut U h]

theorem plus_projected (h:Regular U) (u:ℝ) :
    plusDamping cut U u*actualPi cut U=plusDamping cut U u := by
  obtain ⟨V,d,he⟩:=spectral_exists (actualH cut U) (actual_safe cut U h).self
  rw [plus_spectral cut U he h,actualPi_spectral cut U he h,spectral_mul]
  congr 1
  funext i
  simp only [Pi.mul_apply]
  unfold occ
  split_ifs <;> ring

theorem minus_projected (h:Regular U) (u:ℝ) :
    minusDamping cut U u*actualQ cut U=minusDamping cut U u := by
  obtain ⟨V,d,he⟩:=spectral_exists (actualH cut U) (actual_safe cut U h).self
  unfold actualQ
  rw [minus_spectral cut U he h,actualPi_spectral cut U he h,←spectral_one V,spectral_sub,spectral_mul]
  congr 1
  funext i
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
  unfold occ
  split_ifs <;> ring

theorem creation_double_projected (h:Regular U) (u:ℝ) :
    creationTensor cut U u*(actualQ cut U).map star=creationTensor cut U u := by
  unfold creationTensor
  rw [mul_assoc,←Q_quaternionic cut U h,←mul_assoc,minus_projected cut U h]

theorem plus_creation_double_projected (h:Regular U) (u:ℝ) :
    (plusDamping cut U u*pairingJ)*(actualPi cut U).map star=plusDamping cut U u*pairingJ := by
  rw [mul_assoc,←Pi_quaternionic cut U h,←mul_assoc,plus_projected cut U h]

/-- The removal tensor is the adjoint of the positive projected pairing;
the double projected identity has the reversed adjoint order. -/
theorem removal_double_projected (h:Regular U) (u:ℝ) :
    star ((actualPi cut U).map star)*removalTensor cut U u=removalTensor cut U u := by
  unfold removalTensor
  rw [←star_mul,plus_creation_double_projected cut U h]

#print axioms pairingJ_row
#print axioms pairingJ_col
#print axioms actual_excitation_tensor_locality
#print axioms Pi_quaternionic
#print axioms creation_double_projected
#print axioms removal_double_projected
end Step18Aux.LocalHeat
