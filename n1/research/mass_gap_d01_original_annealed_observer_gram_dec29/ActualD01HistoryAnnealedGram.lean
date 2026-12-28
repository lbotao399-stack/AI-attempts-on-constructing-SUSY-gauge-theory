import XuGap.ActualD01HistoryCenteredUltrasoft
namespace XuGap.ActualD01HistoryAnnealedGram
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01PhysicalRowNorm ActualD01HistoryWindow
open ActualD01HistoryHighBound ActualD01HistoryUltrasoft ActualD01OriginalTwoSource
open ActualD01PhysicalHeightDensity ActualU2VacuumLaw ActualD01SingularOpposite
open ActualD01HeightSourceBound ActualU2NativeQuaternionicBasis XuGap.OriginalMeasure
variable {n:ℕ} [NeZero n]
/-- Exact original ordered regular opposite coefficient bounded by the true
inverse row at one end and the original row at the other. -/
theorem regular_word_inverse_row_bound (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0)
    (hd:IsUnit (overlap U)) (f g:Slot n → ℂ):
    ‖fieldWord U masslessTuning 2 ![f,g]‖≤
      ‖vacuum U masslessTuning‖*‖rowEuc f‖*‖rowEuc (g ᵥ*(overlap U)⁻¹)‖ := by
  let T:Op n:=(overlap U)⁻¹
  have hd₁:((g ᵥ*(T*(-charge)))⬝ᵥf)=(g ᵥ*T)⬝ᵥ((-charge)*ᵥf) := by
    rw [←Matrix.vecMul_vecMul,Matrix.dotProduct_mulVec]
  have he:rowEuc ((-charge)*ᵥf)=Matrix.toEuclideanLin (-charge) (rowEuc f):=by ext i; rfl
  have hc:star (-charge:Op n)*(-charge)=1:=by rw [star_neg,neg_mul,mul_neg,neg_neg,charge_unitarity]
  rw [original_two_word β U ha hd,norm_mul,hd₁,←row_euc_dot,he]
  have hb:‖⟪cvec (rowEuc (g ᵥ*T)),Matrix.toEuclideanLin (-charge) (rowEuc f)⟫_ℂ‖ ≤ ‖cvec (rowEuc (g ᵥ*T))‖ * ‖Matrix.toEuclideanLin (-charge) (rowEuc f)‖ := norm_inner_le_norm _ _
  rw [conjugate_norm,unitary_euc_norm _ hc] at hb
  calc
    _≤(‖rowEuc (g ᵥ*T)‖*‖rowEuc f‖)*‖vacuum U masslessTuning‖:=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _=_:=by ring
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω] (h:HaarHistory r (Ω:=Ω))
/-- Actual simple row Gram budget in the one original p0-weighted joint history. -/
def rowGramBudget (f:Ω → r.slots → ℂ) (ω:Ω):ℝ:=
  liftedVacuumDensity r h ω*‖rowEuc (f ω)‖^2
theorem row_gram_budget_nonneg (f:Ω → r.slots → ℂ) (ω:Ω):0≤rowGramBudget r h f ω:=
  mul_nonneg (lifted_vacuum_nonnegative r h ω) (sq_nonneg _)
theorem original_opposite_inverse_row_density_bound (f g:Ω → r.slots → ℂ)
    (hf:∀ ω,f ω ᵥ*chir=f ω) (hg:∀ ω,g ω ᵥ*chir= -g ω) (ω:Ω):
    ‖historyDensity r h 2 (fun x=>![f x,g x]) ω‖≤
      liftedVacuumDensity r h ω*‖rowEuc (f ω)‖*‖rowEuc (g ω ᵥ*(overlap (h.links ω))⁻¹)‖ := by
  let U:=h.links ω
  by_cases ha:gaugeDensity r.beta U=0
  · simp [historyDensity,liftedVacuumDensity,originalVacuumDensity,U,ha]
  by_cases hd:IsUnit (overlap U)
  · have hb:=regular_word_inverse_row_bound r.beta U ha hd (f ω) (g ω)
    have hv:‖vacuum U masslessTuning‖=(vacuum U masslessTuning).re:=by
      have hr:(vacuum U masslessTuning)=((vacuum U masslessTuning).re:ℂ):=
        (Complex.conj_eq_iff_re.mp (vacuum_real r.beta U _ r.geometry.even ha)).symm
      calc
        _=‖((vacuum U masslessTuning).re:ℂ)‖:=congrArg norm hr
        _=_:=by rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_of_nonneg (vacuum_nonnegative r.beta U r.geometry.even ha _ le_rfl)
    have hw:gaugeDensity r.beta U≥0:=density_nonneg _ _
    have hp:0<partition r:=partition_pos r
    unfold historyDensity liftedVacuumDensity
    change ‖(gaugeDensity r.beta U:ℂ)*fieldWord U masslessTuning 2 ![f ω,g ω]/actualU1VacuumDenominator r‖≤_
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,actual_partition,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,original_vacuum_density_weight]
    rw [hv] at hb
    calc
      _≤gaugeDensity r.beta U*((vacuum U masslessTuning).re*‖rowEuc (f ω)‖*‖rowEuc (g ω ᵥ*(overlap U)⁻¹)‖)/partition r:=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hw) hp.le
      _=_:=by unfold weight; ring
  · have hunit:¬IsUnit (r.actualD U):=by simpa [fixed_massless_literal] using hd
    have hz:=singular_opposite_original_word_zero r U ha hunit _ _ (hf ω) (hg ω)
    unfold historyDensity
    change ‖(gaugeDensity r.beta U:ℂ)*fieldWord U masslessTuning 2 ![f ω,g ω]/actualU1VacuumDenominator r‖≤_
    rw [hz,mul_zero,zero_div,norm_zero]
    exact mul_nonneg (mul_nonneg (lifted_vacuum_nonnegative r h ω) (norm_nonneg _)) (norm_nonneg _)
/-- Weighted Young at a draw, using only the original two row source and
original p0. This is not pointwise observer coercivity. -/
theorem original_history_annealed_young_pointwise (t:ℝ) (ht:0<t)
    (f g:Ω → r.slots → ℂ) (hf:∀ ω,f ω ᵥ*chir=f ω) (hg:∀ ω,g ω ᵥ*chir= -g ω) (ω:Ω):
    ‖historyDensity r h 2 (fun x=>![f x,g x]) ω‖≤
      (t*rowGramBudget r h f ω+t⁻¹*fullInverseBudget r h g ω)/2 := by
  let x:=‖rowEuc (f ω)‖
  let y:=‖rowEuc (g ω ᵥ*(overlap (h.links ω))⁻¹)‖
  let ρ:=liftedVacuumDensity r h ω
  have hb:=original_opposite_inverse_row_density_bound r h f g hf hg ω
  have hxy:x*y≤(t*x^2+t⁻¹*y^2)/2:=by
    have hs:=sq_nonneg (t*x-y)
    have he:t*((t*x^2+t⁻¹*y^2)/2)=((t*x)^2+y^2)/2:=by field_simp [ne_of_gt ht]; ring
    by_contra! hlt
    have hh:=mul_lt_mul_of_pos_left hlt ht
    rw [he] at hh
    nlinarith only [hs,hh]
  have hm:=mul_le_mul_of_nonneg_left hxy (lifted_vacuum_nonnegative r h ω)
  apply hb.trans
  change ρ*x*y≤(t*(ρ*x^2)+t⁻¹*(ρ*y^2))/2
  nlinarith only [hm]
/-- A nonzero signed original opposite pair and a true same-history inverse
budget imply an annealed Gram lower for a deterministic physical direction.
The actual nonzero reflected margin and inverse estimates remain premises. -/
theorem actual_annealed_observer_gram_lower (m c:ℝ) (hm:0<m) (hc:0<c)
    (f g:Ω → r.slots → ℂ) (hf:∀ ω,f ω ᵥ*chir=f ω) (hg:∀ ω,g ω ᵥ*chir= -g ω)
    (hA:Integrable (rowGramBudget r h f) h.law)
    (hM:Integrable (fullInverseBudget r h g) h.law)
    (hW:Integrable (historyDensity r h 2 (fun x=>![f x,g x])) h.law)
    (hbound:(∫ ω,fullInverseBudget r h g ω ∂h.law)≤m)
    (hnonzero:c≤‖historyWord r h 2 (fun x=>![f x,g x])‖):
    c^2/m≤∫ ω,rowGramBudget r h f ω ∂h.law := by
  let t:=m/c
  have ht:0<t:=div_pos hm hc
  let w:=fun ω=>(t*rowGramBudget r h f ω+t⁻¹*fullInverseBudget r h g ω)/2
  have hwt:Integrable (fun ω=>t*rowGramBudget r h f ω) h.law:=hA.const_mul _
  have hwm:Integrable (fun ω=>t⁻¹*fullInverseBudget r h g ω) h.law:=hM.const_mul _
  have hw:Integrable w h.law:=(hwt.add hwm).div_const _
  have hle:∀ ω,‖historyDensity r h 2 (fun x=>![f x,g x]) ω‖≤w ω:=
    original_history_annealed_young_pointwise r h t ht f g hf hg
  have hi:‖historyWord r h 2 (fun x=>![f x,g x])‖≤∫ ω,‖historyDensity r h 2 (fun x=>![f x,g x]) ω‖ ∂h.law:=
    norm_integral_le_integral_norm _
  have htotal:=hnonzero.trans (hi.trans (integral_mono hW.norm hw hle))
  have he:(∫ ω,w ω ∂h.law)=(t*(∫ ω,rowGramBudget r h f ω ∂h.law)+t⁻¹*(∫ ω,fullInverseBudget r h g ω ∂h.law))/2:=by
    dsimp [w]
    rw [integral_div,integral_add hwt hwm,integral_const_mul,integral_const_mul]
  rw [he] at htotal
  have hmul:=mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht.le)
  have htM:t⁻¹*m=c:=by dsimp [t]; field_simp [ne_of_gt hm,ne_of_gt hc]
  rw [htM] at hmul
  have hlow:c≤t*(∫ ω,rowGramBudget r h f ω ∂h.law):=by linarith only [htotal,hmul]
  apply (div_le_iff₀ hm).2
  dsimp [t] at hlow
  have hmulc:=mul_le_mul_of_nonneg_right hlow hc.le
  field_simp [ne_of_gt hc] at hmulc
  nlinarith only [hmulc]
#print axioms regular_word_inverse_row_bound
#print axioms row_gram_budget_nonneg
#print axioms original_opposite_inverse_row_density_bound
#print axioms original_history_annealed_young_pointwise
#print axioms actual_annealed_observer_gram_lower
end
end XuGap.ActualD01HistoryAnnealedGram
