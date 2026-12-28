import XuGap.ActualD01HistoryHighTelescope
namespace XuGap.ActualD01HistoryDiscrepancyColumn
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace BigOperators
open Finset MeasureTheory ActualFiniteSU2OverlapU01 ActualD01HistoryWindow ActualD01HistoryHighBound
open ActualD01PhysicalWindowSplit ActualD01PhysicalHighBound ActualD01PhysicalRowNorm
open ActualD01NativeInverse ActualD01SpectralProjection ActualD01OriginalTwoSource
open ActualD01OriginalMaskedLinearity ActualD01HistoryHighTelescope ActualD01SingularOpposite
open ActualD01EnergyFilterBound ActualU2NativeQuaternionicBasis
open XuGap.OriginalMeasure.Occupied
variable {n:ℕ} [NeZero n]
/-- Actual coordinate expansion of the original ordered source, valid even singular. -/
theorem original_two_right_basis (U:Config n) (f g:Slot n → ℂ):
    fieldWord U masslessTuning 2 ![f,g]=
      ∑ i:Slot n,g i*fieldWord U masslessTuning 2 ![f,Pi.single i 1] := by
  have hg:g=∑ i:Slot n,g i • (Pi.single i (1:ℂ):Slot n→ℂ):=by
    ext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  simp only [original_two_word_bra]
  conv_lhs => rw [hg]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
theorem original_two_left_basis (U:Config n) (f g:Slot n → ℂ):
    fieldWord U masslessTuning 2 ![f,g]=
      ∑ i:Slot n,f i*fieldWord U masslessTuning 2 ![Pi.single i 1,g] := by
  have hf:f=∑ i:Slot n,f i • (Pi.single i (1:ℂ):Slot n→ℂ):=by
    ext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  simp only [original_two_word_bra]
  conv_lhs => rw [hf]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
theorem high_projection_minus_chir (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0)
    (q:ℝ) (g:Slot n → ℂ) (hg:g ᵥ* chir= -g):
    (g ᵥ*highProjection U q) ᵥ*chir= -(g ᵥ*highProjection U q) := by
  have hc:=energyMask_commutes U (fun x=>decide (q^2<x)) chir (energy_chir_commutes β U ha)
  change Commute (highProjection U q) chir at hc
  rw [Matrix.vecMul_vecMul,hc.eq,←Matrix.vecMul_vecMul,hg,Matrix.neg_vecMul]
variable (r:ActualU1FiniteRegulator)
theorem original_opposite_high_transfer (U:r.gaugeConfig) (ha:gaugeDensity r.beta U≠0) (q:ℝ)
    (f g:r.slots → ℂ) (hf:f ᵥ* chir=f) (hg:g ᵥ* chir= -g):
    fieldWord U masslessTuning 2 ![f ᵥ*highProjection U q,g]=
      fieldWord U masslessTuning 2 ![f,g ᵥ*highProjection U q] := by
  by_cases hd:IsUnit (overlap U)
  · let E:=highProjection U q
    let T:Op r.geometry.n:=(overlap U)⁻¹
    let K:=centeredInverse U
    have hEK: E*K=K*E:=(energyMask_commutes U _ K (energy_inverse_commutes r.beta U ha hd)).eq
    have hET:E*T=T*E:=by
      rw [show T=K+1 by unfold T K centeredInverse; abel,mul_add,add_mul,hEK,one_mul,mul_one]
    rw [original_two_word r.beta U ha hd,original_two_word r.beta U ha hd]
    change ((g ᵥ*(T*(-charge)))⬝ᵥ(f ᵥ*E))*_=
      (((g ᵥ*E) ᵥ*(T*(-charge)))⬝ᵥf)*_
    congr 1
    calc
      _=(g ᵥ*(T*(-charge)))⬝ᵥ(Eᵀ*ᵥf):=by rw [Matrix.mulVec_transpose]
      _=g⬝ᵥ ((T*(-charge))*ᵥ(Eᵀ*ᵥf)):=(Matrix.dotProduct_mulVec g _ _).symm
      _=g⬝ᵥ (((T*(-charge))*Eᵀ)*ᵥf):=by rw [Matrix.mulVec_mulVec]
      _=g⬝ᵥ ((T*((-charge)*Eᵀ))*ᵥf):=by rw [mul_assoc]
      _=g⬝ᵥ ((T*(E*(-charge)))*ᵥf):=by rw [high_charge_right r.beta U ha q]
      _=g⬝ᵥ ((E*(T*(-charge)))*ᵥf):=by rw [←mul_assoc,←hET,mul_assoc]
      _=((g ᵥ*E) ᵥ*(T*(-charge)))⬝ᵥf:=by rw [Matrix.vecMul_vecMul,Matrix.dotProduct_mulVec]
  · have hunit:¬IsUnit (r.actualD U):=by simpa [fixed_massless_literal] using hd
    rw [singular_opposite_original_word_zero r U ha hunit _ _ (high_plus_chir r.beta U ha q f hf) hg]
    exact (singular_opposite_original_word_zero r U ha hunit f _ hf
      (high_projection_minus_chir r.beta U ha q g hg)).symm
variable {Ω:Type*} [MeasurableSpace Ω] (h:HaarHistory r (Ω:=Ω))
def discrepancyColumn (f:Ω → r.slots → ℂ) (ω:Ω):r.slots → ℂ:=
  fun i=>historyDensity r h 2 (fun x=>![f x,Pi.single i 1]) ω
theorem original_history_column_expand (f g:Ω → r.slots → ℂ) (ω:Ω):
    historyDensity r h 2 (fun x=>![f x,g x]) ω=g ω⬝ᵥdiscrepancyColumn r h f ω := by
  unfold historyDensity discrepancyColumn dotProduct
  rw [original_two_right_basis,mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold historyDensity
  ring
def leftDiscrepancyColumn (g:Ω → r.slots → ℂ) (ω:Ω):r.slots → ℂ:=
  fun i=>historyDensity r h 2 (fun x=>![Pi.single i 1,g x]) ω
theorem original_history_left_column_expand (f g:Ω → r.slots → ℂ) (ω:Ω):
    historyDensity r h 2 (fun x=>![f x,g x]) ω=f ω⬝ᵥleftDiscrepancyColumn r h g ω := by
  unfold historyDensity leftDiscrepancyColumn dotProduct
  rw [original_two_left_basis,mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold historyDensity
  ring
theorem row_high_contraction (U:r.gaugeConfig) (q:ℝ) (g:r.slots → ℂ):
    ‖rowEuc (g ᵥ* highProjection U q)‖≤‖rowEuc g‖ := by
  let E:=highProjection U q
  have hEs:star E=E:=energyMask_selfadjoint U _
  have hEn:‖E‖≤1:=projection_norm_le E (energyMask_idempotent U _) hEs
  have hd:Matrix.toEuclideanLin (star E) (cvec (rowEuc g))=cvec (rowEuc (g ᵥ* E)):=by
    ext i
    simp only [Matrix.toEuclideanLin_apply,cvec_apply,rowEuc_apply]
    change (star E*ᵥ fun j=>star (g j)) i=star ((g ᵥ* E) i)
    simp [Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.star_eq_conjTranspose,star_sum,star_mul,mul_comm]
  change ‖rowEuc (g ᵥ*E)‖≤_
  rw [←conjugate_norm (rowEuc (g ᵥ*E)),←hd,hEs]
  calc
    _≤‖E‖*‖cvec (rowEuc g)‖:=Matrix.l2_opNorm_mulVec _ _
    _≤_:=by rw [conjugate_norm]; nlinarith [norm_nonneg (rowEuc g)]
theorem history_high_discrepancy_column_bound (q:ℝ) (f g:Ω → r.slots → ℂ)
    (hf:∀ ω,f ω ᵥ* chir=f ω) (hg:∀ ω,g ω ᵥ* chir= -g ω)
    (ω:Ω):
    ‖highDensity r h q f g ω‖≤‖rowEuc (g ω)‖*‖rowEuc (discrepancyColumn r h f ω)‖ := by
  let U:=h.links ω
  by_cases ha:gaugeDensity r.beta U=0
  · simp [highDensity,historyDensity,U,ha]
    positivity
  · have he:highDensity r h q f g ω=
        historyDensity r h 2 (fun x=>![f x,g x ᵥ*highProjection (h.links x) q]) ω:=by
      unfold highDensity historyDensity highRows
      rw [original_opposite_high_transfer r U ha q _ _ (hf ω) (hg ω)]
    rw [he,original_history_column_expand]
    have hn:‖(g ω ᵥ*highProjection U q)⬝ᵥdiscrepancyColumn r h f ω‖≤
        ‖rowEuc (g ω ᵥ*highProjection U q)‖*‖rowEuc (discrepancyColumn r h f ω)‖:=by
      rw [←row_euc_dot]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [conjugate_norm])
    exact hn.trans (mul_le_mul_of_nonneg_right (row_high_contraction r U q (g ω)) (norm_nonneg _))
/-- The second endpoint discrepancy stays on the same original pair; the high
mask is already on the other row, so no transfer or global invertibility is needed. -/
theorem history_high_left_discrepancy_column_bound (q:ℝ) (f g:Ω → r.slots → ℂ)
    (ω:Ω):
    ‖highDensity r h q f g ω‖≤‖rowEuc (f ω)‖*‖rowEuc (leftDiscrepancyColumn r h g ω)‖ := by
  unfold highDensity highRows
  rw [original_history_left_column_expand]
  have hn:‖(f ω ᵥ*highProjection (h.links ω) q)⬝ᵥleftDiscrepancyColumn r h g ω‖≤
      ‖rowEuc (f ω ᵥ*highProjection (h.links ω) q)‖*‖rowEuc (leftDiscrepancyColumn r h g ω)‖:=by
    rw [←row_euc_dot]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [conjugate_norm])
  exact hn.trans (mul_le_mul_of_nonneg_right (row_high_contraction r (h.links ω) q (f ω)) (norm_nonneg _))
/-- Original whole-coordinate source budget, in the literal same history and denominator.
If the actual Probe estimate supplies sqrt(a) times this norm integral, the
comparison discrepancy is paid without a global inverse moment. -/
theorem original_history_discrepancy_integral (q a P ε:ℝ) (_ha:0<a) (hP:0≤P)
    (f g:Ω → r.slots → ℂ) (hf:∀ ω,f ω ᵥ* chir=f ω) (hg:∀ ω,g ω ᵥ* chir= -g ω)
    (hcap:∀ ω,‖rowEuc (g ω)‖≤Real.sqrt a*P)
    (hcol:Integrable (fun ω=>‖rowEuc (discrepancyColumn r h f ω)‖) h.law)
    (hsmall:Real.sqrt a*(∫ ω,‖rowEuc (discrepancyColumn r h f ω)‖ ∂h.law)≤ε)
    (hm:AEStronglyMeasurable (highDensity r h q f g) h.law):
    (∫ ω,‖highDensity r h q f g ω‖ ∂h.law)≤P*ε := by
  let C:=fun ω=>‖rowEuc (discrepancyColumn r h f ω)‖
  have hi:Integrable (fun ω=>(Real.sqrt a*P)*C ω) h.law:=hcol.const_mul _
  have hle:∀ ω,‖highDensity r h q f g ω‖≤(Real.sqrt a*P)*C ω:=fun ω=>
    (history_high_discrepancy_column_bound r h q f g hf hg ω).trans
      (mul_le_mul_of_nonneg_right (hcap ω) (norm_nonneg _))
  have hfi:Integrable (fun ω=>‖highDensity r h q f g ω‖) h.law:=by
    apply hi.mono' hm.norm
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hle ω
  calc
    _≤∫ ω,(Real.sqrt a*P)*C ω ∂h.law:=integral_mono hfi hi hle
    _=P*(Real.sqrt a*(∫ ω,C ω ∂h.law)):=by rw [integral_const_mul]; ring
    _≤_:=mul_le_mul_of_nonneg_left hsmall hP
theorem original_history_left_discrepancy_integral (q a P ε:ℝ) (_ha:0<a) (hP:0≤P)
    (f g:Ω → r.slots → ℂ)
    (hcap:∀ ω,‖rowEuc (f ω)‖≤Real.sqrt a*P)
    (hcol:Integrable (fun ω=>‖rowEuc (leftDiscrepancyColumn r h g ω)‖) h.law)
    (hsmall:Real.sqrt a*(∫ ω,‖rowEuc (leftDiscrepancyColumn r h g ω)‖ ∂h.law)≤ε)
    (hm:AEStronglyMeasurable (highDensity r h q f g) h.law):
    (∫ ω,‖highDensity r h q f g ω‖ ∂h.law)≤P*ε := by
  let C:=fun ω=>‖rowEuc (leftDiscrepancyColumn r h g ω)‖
  have hi:Integrable (fun ω=>(Real.sqrt a*P)*C ω) h.law:=hcol.const_mul _
  have hle:∀ ω,‖highDensity r h q f g ω‖≤(Real.sqrt a*P)*C ω:=fun ω=>
    (history_high_left_discrepancy_column_bound r h q f g ω).trans
      (mul_le_mul_of_nonneg_right (hcap ω) (norm_nonneg _))
  have hfi:Integrable (fun ω=>‖highDensity r h q f g ω‖) h.law:=by
    apply hi.mono' hm.norm
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hle ω
  calc
    _≤∫ ω,(Real.sqrt a*P)*C ω ∂h.law:=integral_mono hfi hi hle
    _=P*(Real.sqrt a*(∫ ω,C ω ∂h.law)):=by rw [integral_const_mul]; ring
    _≤_:=mul_le_mul_of_nonneg_left hsmall hP
#print axioms original_history_left_discrepancy_integral
#print axioms original_history_discrepancy_integral
#print axioms original_two_right_basis
#print axioms original_two_left_basis
#print axioms high_projection_minus_chir
#print axioms original_opposite_high_transfer
#print axioms original_history_column_expand
#print axioms original_history_left_column_expand
#print axioms row_high_contraction
#print axioms history_high_discrepancy_column_bound
#print axioms history_high_left_discrepancy_column_bound
end
end XuGap.ActualD01HistoryDiscrepancyColumn
