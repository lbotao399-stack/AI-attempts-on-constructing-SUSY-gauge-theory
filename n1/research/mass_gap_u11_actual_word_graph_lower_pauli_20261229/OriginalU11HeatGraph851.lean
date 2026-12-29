import XuGap.OriginalU11WordDensity851
import XuGap.ActualReadSmoothGraph

/-! Actual original positive Euclidean translation e^{-tH} is
graph-regularizing on the physical Hilbert space, prior to charges. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S:JointSpectrum H)

def originalWordHeatSymbol851 (t:ℝ) (x:FourMomentum):ℂ :=
  Real.exp (-t*max x.1 0)

theorem originalWordHeatUnit851 {t:ℝ} (ht:0≤t) (x:FourMomentum):
    ‖originalWordHeatSymbol851 t x‖≤1:=by
  rw [originalWordHeatSymbol851,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _),←Real.exp_zero]
  apply Real.exp_le_exp.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_max_right _ _)

theorem originalWordHeatBounded851 {t:ℝ} (ht:0≤t):
    BoundedSymbol (originalWordHeatSymbol851 t):=by
  refine ⟨?_,1,originalWordHeatUnit851 ht⟩
  apply Continuous.measurable
  unfold originalWordHeatSymbol851
  fun_prop

theorem originalWordHeatBandCost851 {t:ℝ} (ht:0≤t) (j:ℕ) (x:FourMomentum):
    ‖sliceSymbol j x*originalWordHeatSymbol851 t x‖≤Real.exp (-t*j):=by
  by_cases h:(j=0 ∨ (j:ℝ)<x.1) ∧ x.1≤(j:ℝ)+1
  · rw [sliceSymbol,if_pos h,one_mul,originalWordHeatSymbol851,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hj:(j:ℝ)≤max x.1 0:=by
      rcases h.1 with hz|hz
      · simp [hz]
      · exact hz.le.trans (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left hj ht]
  · simp [sliceSymbol,h,Real.exp_nonneg]

theorem originalWordHeatPolynomial851 {t:ℝ} (ht:0<t) (m:ℕ):
    ∃ C:ℝ,0≤C ∧ ∀ j:ℕ,(1+(j:ℝ))^m*Real.exp (-t*(j:ℝ))≤C:=by
  let f:ℕ→ℝ:=fun j=>(j:ℝ)^m*Real.exp (-t*(j:ℝ))
  have hs:Summable f:=Real.summable_pow_mul_exp_neg_nat_mul m ht
  have hf:∀ j,0≤f j:=fun _=>by unfold f; positivity
  refine ⟨Real.exp t*(∑' n,f n),mul_nonneg (Real.exp_nonneg _) (tsum_nonneg hf),fun j=>?_⟩
  calc
    _=Real.exp t*f (j+1):=by
      unfold f
      have he:Real.exp (-t*(j:ℝ))=Real.exp t*Real.exp (-t*((j:ℝ)+1)):=by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [he]
      push_cast
      ring
    _≤_:=mul_le_mul_of_nonneg_left (hs.le_tsum _ fun j _=>hf j) (Real.exp_nonneg _)

omit [CompleteSpace H] in
include S in
theorem originalWordHeatSmooth851 {t:ℝ} (ht:0<t) (v:H):
    S.read (originalWordHeatSymbol851 t) v∈S.resolution.smooth:=by
  intro m
  obtain ⟨C,hC,h⟩:=originalWordHeatPolynomial851 ht m
  refine ⟨C*‖v‖,fun j=>?_⟩
  change (1+(j:ℝ))^m*‖S.read (sliceSymbol j) (S.read (originalWordHeatSymbol851 t) v)‖≤_
  rw [←ContinuousLinearMap.mul_apply,←S.mul (slice_bounded j) (originalWordHeatBounded851 ht.le)]
  have hcost:‖S.read (fun p=>sliceSymbol j p*originalWordHeatSymbol851 t p)‖≤Real.exp (-t*(j:ℝ)):=
    S.cost ((slice_bounded j).product (originalWordHeatBounded851 ht.le)) _ (originalWordHeatBandCost851 ht.le j)
  calc
    _≤(1+(j:ℝ))^m*(Real.exp (-t*(j:ℝ))*‖v‖):=
      mul_le_mul_of_nonneg_left ((S.read _).le_of_opNorm_le hcost _) (by positivity)
    _≤_:=by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)

def originalWordHeatMap851 {t:ℝ} (ht:0<t):H→ₗ[ℂ]S.resolution.smooth :=
  (S.read (originalWordHeatSymbol851 t)).toLinearMap.codRestrict _
    (originalWordHeatSmooth851 S ht)

omit [CompleteSpace H] in
theorem originalWordHeatMap_bound851 {t:ℝ} (ht:0<t) (m:ℕ):
    ∃ C:ℝ,0≤C∧∀ v:H,S.resolution.pieces.p m (originalWordHeatMap851 S ht v)≤C*‖v‖:=by
  obtain ⟨C,hC,h⟩:=originalWordHeatPolynomial851 ht m
  refine ⟨C,hC,fun v=>?_⟩
  apply S.resolution.pieces.least
  intro j
  change (1+(j:ℝ))^m*‖S.read (sliceSymbol j) (S.read (originalWordHeatSymbol851 t) v)‖≤_
  rw [←ContinuousLinearMap.mul_apply,←S.mul (slice_bounded j) (originalWordHeatBounded851 ht.le)]
  have hcost:‖S.read (fun p=>sliceSymbol j p*originalWordHeatSymbol851 t p)‖≤Real.exp (-t*(j:ℝ)):=
    S.cost ((slice_bounded j).product (originalWordHeatBounded851 ht.le)) _ (originalWordHeatBandCost851 ht.le j)
  calc
    _≤(1+(j:ℝ))^m*(Real.exp (-t*(j:ℝ))*‖v‖):=
      mul_le_mul_of_nonneg_left ((S.read _).le_of_opNorm_le hcost _) (by positivity)
    _≤_:=by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)

def originalWordHeatTime851 (n:ℕ):ℝ := 1/(1+(n:ℝ))
theorem originalWordHeatTime_pos851 (n:ℕ):0<originalWordHeatTime851 n:=by unfold originalWordHeatTime851; positivity

omit [CompleteSpace H] in
theorem originalWordHeatMap_approx851 (v:S.resolution.smooth) (m:ℕ):
    Tendsto (fun n=>S.resolution.pieces.p m
      (originalWordHeatMap851 S (originalWordHeatTime_pos851 n) v-v)) atTop (𝓝 0):=by
  have hOne:BoundedSymbol (fun _:FourMomentum=>1):=⟨measurable_const,1,fun _=>norm_one.le⟩
  have hTime:Tendsto originalWordHeatTime851 atTop (𝓝 0):=by
    change Tendsto (fun n:ℕ=>1/(1+(n:ℝ))) atTop (𝓝 0)
    simpa [add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hPoint (p:FourMomentum):Tendsto (fun n=>originalWordHeatSymbol851 (originalWordHeatTime851 n) p) atTop (𝓝 1):=by
    have hh:=Real.continuous_exp.continuousAt.tendsto.comp ((hTime.neg).mul_const (max p.1 0))
    have hhh:=Complex.continuous_ofReal.continuousAt.tendsto.comp hh
    change Tendsto (fun n=>((Real.exp (-originalWordHeatTime851 n*max p.1 0):ℝ):ℂ)) atTop (𝓝 1)
    simpa only [Function.comp_def,neg_mul,zero_mul,neg_zero,Real.exp_zero,Complex.ofReal_one] using hhh
  have h:=actualReadSmooth_graph_tendsto S
    (fun n=>originalWordHeatSymbol851 (originalWordHeatTime851 n)) (fun _=>1)
    (fun n=>originalWordHeatBounded851 (originalWordHeatTime_pos851 n).le)
    hOne (K:=2) (by norm_num) (fun n p=>(norm_sub_le _ _).trans (by
      rw [norm_one]; linarith [originalWordHeatUnit851 (originalWordHeatTime_pos851 n).le p]))
    hPoint v m
  refine h.congr' (Eventually.of_forall fun n=>?_ )
  have ha:actualReadSmooth S (originalWordHeatSymbol851 (originalWordHeatTime851 n))
      (originalWordHeatBounded851 (originalWordHeatTime_pos851 n).le) v=
      originalWordHeatMap851 S (originalWordHeatTime_pos851 n) v:=rfl
  have hb:actualReadSmooth S (fun _=>1) hOne v=v:=by
    apply Subtype.ext
    change S.read (fun _=>1) v=v
    rw [S.one,ContinuousLinearMap.one_apply]
  rw [ha,hb]

omit [CompleteSpace H] in
theorem originalWordHeatDense851 (W:Submodule ℂ S.resolution.smooth)
    (hDense:Dense (↑(W.map S.resolution.smooth.subtype):Set H))
    (hWord:∀ (t:ℝ) (ht:0<t) (w:S.resolution.smooth),w∈W → originalWordHeatMap851 S ht w∈W):
    OriginalWordGraphDense851 S W :=
  originalGraphDense_of_heatWords851 S W hDense
    (fun n=>originalWordHeatMap851 S (originalWordHeatTime_pos851 n))
    (fun n m=>originalWordHeatMap_bound851 S (originalWordHeatTime_pos851 n) m)
    (originalWordHeatMap_approx851 S)
    (fun n w hw=>hWord _ (originalWordHeatTime_pos851 n) w hw)

#print axioms XuGap.NativeSchwartz.originalWordHeatUnit851
#print axioms XuGap.NativeSchwartz.originalWordHeatBounded851
#print axioms XuGap.NativeSchwartz.originalWordHeatBandCost851
#print axioms XuGap.NativeSchwartz.originalWordHeatPolynomial851
#print axioms XuGap.NativeSchwartz.originalWordHeatSmooth851
#print axioms XuGap.NativeSchwartz.originalWordHeatMap_bound851
#print axioms XuGap.NativeSchwartz.originalWordHeatMap_approx851
#print axioms XuGap.NativeSchwartz.originalWordHeatDense851
end XuGap.NativeSchwartz
