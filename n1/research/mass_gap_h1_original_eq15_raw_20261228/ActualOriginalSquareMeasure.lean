import XuGap.ActualPositiveFrequencyMeasure
import XuGap.ActualMovingCore
import XuGap.RecoverCentered
import XuGap.ActualEffectSpatialDomination
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G₀ : Superalgebra T.resolution.smooth)
variable (p : EnergyCut (G₀.P 0) T.cut) {E r : ℝ} (he : 0<E)
variable (F G : Module.End ℂ T.resolution.smooth)
variable (hFG : ∀ u v:T.resolution.smooth,⟪(F u:H),(v:H)⟫_ℂ=⟪(u:H),(G v:H)⟫_ℂ)
variable (c : ℝ) (Y : H→L[ℂ] H)
variable (hY : ∀ v:H,Y v=T.cut E ((F*G-(↑c:ℂ) • 1) (p.core he.le v)))

include hFG hY in
omit [CompleteSpace H] in
theorem actualOriginalSquare_moving_matrix (v : H) (hv : T.cut E v=v) (x : Momentum) :
    (⟪v,T.moving Y E r x v⟫_ℂ).re =
      ‖(G (T.translate (-(r • x)) (p.core he.le v)):H)‖^2-c*‖v‖^2 := by
  let u := p.core he.le v
  let w := T.translate (-(r • x)) u
  have hu : (u:H)=v := hv
  rw [actualMoving_core T G₀ p he (F*G-(↑c:ℂ) • 1) Y hY x v,← (T.cut_band E).hermitian,hv]
  change (⟪v,T.move (r • x) ((F*G-(↑c:ℂ) • 1) w:H)⟫_ℂ).re=_
  have hmove := T.move_inner (-(r • x)) v ((F*G-(↑c:ℂ) • 1) w:H)
  rw [neg_neg] at hmove
  rw [← hmove]
  have hw : T.move (-(r • x)) v=(w:H) := by
    change T.move (-(r • x)) v=T.move (-(r • x)) (u:H)
    rw [hu]
  rw [hw]
  change (⟪(w:H),((F*G-(↑c:ℂ) • 1) w:H)⟫_ℂ).re=_
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Module.End.mul_apply,
    Submodule.coe_sub,Submodule.coe_smul,inner_sub_right,inner_smul_right,map_sub]
  have hprod : ⟪(w:H),(F (G w):H)⟫_ℂ=⟪(G w:H),(G w:H)⟫_ℂ := by
    have h := congrArg (starRingEnd ℂ) (hFG (G w) w)
    rw [inner_conj_symm,inner_conj_symm] at h
    exact h
  have hself (x:H) : ⟪x,x⟫_ℂ=((‖x‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x
  rw [hprod,hself (G w:H),hself (w:H)]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
  change ‖(G w:H)‖^2-c*‖(w:H)‖^2=_
  rw [show ‖(w:H)‖=‖v‖ from (T.unitary _ _).trans (congrArg norm hu)]

include hFG hY in
theorem actualOriginalSquare_measure_bound (v : H) (hv : T.cut E v=v)
    (τ : ℝ)
    (hCont : Continuous (fun z:FourMomentum=>‖(G (actualUCore T (r • (-z)) (p.core he.le v)):H)‖^2))
    (b : ℝ) (hb : ‖shellRead actualPositiveFreq τ (T.moving Y E r)‖≤b) :
    (∫ z,‖(G (actualUCore T (r • (-z)) (p.core he.le v)):H)‖^2 ∂actualPositiveFrequencyMeasure τ)≤
      (b+c)*‖v‖^2 := by
  rw [actualPositiveFrequencyMeasure_integral τ _ hCont]
  have hi (x:Momentum) : ‖(G (actualUCore T (r • (-splitPosition (shellShift τ x))) (p.core he.le v)):H)‖^2 =
      (⟪v,T.moving Y E r (shellShift τ x) v⟫_ℂ).re+c*‖v‖^2 := by
    rw [actualOriginalSquare_moving_matrix T G₀ p he F G hFG c Y hY v hv]
    have hEq : actualUCore T (r • (-splitPosition (shellShift τ x))) (p.core he.le v)=
        T.translate (-(r • shellShift τ x)) (p.core he.le v) := by
      apply Subtype.ext
      change T.U (r • (-splitPosition (shellShift τ x))) (p.core he.le v)=
        T.U (splitPosition (-(r • shellShift τ x))) (p.core he.le v)
      rw [smul_neg]
      congr 2
    rw [hEq]
    ring
  simp_rw [hi,mul_add]
  have hreg := T.moving_regular Y he.le r
  have hInt := hreg.integrable actualPositiveWeight τ
  let ℓ := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H v)
  have hCI : Integrable (fun x=>actualPositiveWeight x*⟪v,T.moving Y E r (shellShift τ x) v⟫_ℂ) := by
    have h := ℓ.integrable_comp hInt
    convert h using 1
    funext x
    unfold ℓ
    rw [map_smul]
    rfl
  have hRealInt : Integrable (fun x=>(actualPositiveWeight x).re*(⟪v,T.moving Y E r (shellShift τ x) v⟫_ℂ).re) := by
    have hi' := Complex.reCLM.integrable_comp hCI
    convert hi' using 1
    funext x
    change _ = (actualPositiveWeight x * ⟪v,T.moving Y E r (shellShift τ x) v⟫_ℂ).re
    rw [actualPositiveWeight_real]
    simp
  have hMassReal : (∫ x,(actualPositiveWeight x).re)=1 := by
    calc
      _ = (∫ x,actualPositiveWeight x).re := by
        simpa only [RCLike.re_eq_complex_re] using (integral_re (μ:=volume) (actualPositiveWeight.integrable (μ:=volume)))
      _ = 1 := by rw [actualPositiveWeight_mass,Complex.one_re]
  have hm : Integrable (fun x : Momentum => (actualPositiveWeight x).re * (c * ‖v‖^2)) :=
    (show Integrable (fun x : Momentum => (actualPositiveWeight x).re) from Complex.reCLM.integrable_comp actualPositiveWeight.integrable).mul_const _
  rw [integral_add hRealInt hm,
    integral_mul_const,hMassReal,one_mul]
  have hRead : (∫ x,(actualPositiveWeight x).re*(⟪v,T.moving Y E r (shellShift τ x) v⟫_ℂ).re) =
      (⟪v,shellRead actualPositiveFreq τ (T.moving Y E r) v⟫_ℂ).re := by
    have heq := shellRead_element hreg actualPositiveFreq τ 0 v v
    simp only [zero_add] at heq
    rw [heq,spaceSmear,actualPositiveFreq_inverse]
    simp only [zero_add]
    have hre := integral_re (μ:=volume) hCI
    change (∫ x,(actualPositiveWeight x*⟪v,T.moving Y E r (shellShift τ x) v⟫_ℂ).re) =
      (∫ x,actualPositiveWeight x*⟪v,T.moving Y E r (shellShift τ x) v⟫_ℂ).re at hre
    rw [← hre]
    apply integral_congr_ae
    filter_upwards with x
    rw [actualPositiveWeight_real]
    simp
  rw [hRead,add_mul]
  refine add_le_add_right ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)) _
  have h := (shellRead actualPositiveFreq τ (T.moving Y E r)).le_of_opNorm_le hb v
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg v)).trans_eq (by ring)

#print axioms XuGap.actualOriginalSquare_moving_matrix
#print axioms XuGap.actualOriginalSquare_measure_bound
end XuGap