import XuGap.ActualPointWindowEq13
import XuGap.SpinOnBand
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
namespace ActualUltraPreHilbert
theorem actualSpin_cutCore_commute (z:ℂ) (E:ℝ) (he:0<E) (x:S.resolution.smooth) :
    S.cut E (X.fields.susy.spin z x)=
      (X.fields.susy.spin z (originalSmoothCut S E x):H) := by
  let Q:=X.fields.susy.spin z
  have hs y : S.cut E (Q (originalSmoothCut S E y))=(Q (originalSmoothCut S E y):H) :=
    X.fields.susy.spin_preserve z X.energy he (by
      change S.cut E (S.cut E y)=_
      rw [← ContinuousLinearMap.mul_apply,S.nested le_rfl]
      rfl)
  apply ext_inner_left ℂ
  intro y
  rw [← (S.cut_band E).hermitian]
  change ⟪(originalSmoothCut S E y:H),(Q x:H)⟫_ℂ=⟪y,(Q (originalSmoothCut S E x):H)⟫_ℂ
  have hh := X.fields.susy.spin_hermitian z (originalSmoothCut S E y) x
  change ⟪(Q (originalSmoothCut S E y):H),(x:H)⟫_ℂ=⟪(originalSmoothCut S E y:H),(Q x:H)⟫_ℂ at hh
  rw [← hh]
  change ⟪(Q (originalSmoothCut S E y):H),(x:H)⟫_ℂ=_
  rw [← hs y,(S.cut_band E).hermitian]
  change ⟪(Q (originalSmoothCut S E y):H),(originalSmoothCut S E x:H)⟫_ℂ=_
  have hh' := X.fields.susy.spin_hermitian z (originalSmoothCut S E y) (originalSmoothCut S E x)
  change ⟪(Q (originalSmoothCut S E y):H),(originalSmoothCut S E x:H)⟫_ℂ=⟪(originalSmoothCut S E y:H),(Q (originalSmoothCut S E x):H)⟫_ℂ at hh'
  rw [hh']
  change ⟪S.cut E y,(Q (originalSmoothCut S E x):H)⟫_ℂ=_
  rw [(S.cut_band E).hermitian,hs x]

theorem actualSpin_windowCore_commute (z:ℂ) (e:ℝ) (he:0<e) (j:ℕ) (x:S.resolution.smooth) :
    actualRawWindowCore S e j (X.fields.susy.spin z x)=
      X.fields.susy.spin z (actualRawWindowCore S e j x) := by
  apply Subtype.ext
  rw [actualEnergyWindow_core_coe e he.le j,actualEnergyWindow_eq S e he.le j]
  unfold actualRawWindowCore
  by_cases hj:j=0
  · simp only [hj,if_true,sub_zero,LinearMap.sub_apply,LinearMap.zero_apply,map_zero]
    exact actualSpin_cutCore_commute X z _ (by positivity) x
  · simp only [hj,if_false,ContinuousLinearMap.sub_apply,LinearMap.sub_apply,map_sub,Submodule.coe_sub]
    rw [actualSpin_cutCore_commute X z _ (by positivity),actualSpin_cutCore_commute X z _
      (mul_pos he (by exact_mod_cast Nat.pos_of_ne_zero hj))]

theorem actualSpin_window_cut (z:ℂ) (e:ℝ) (he:0<e) (j:ℕ) (v:H) :
    (↑(Real.sqrt e⁻¹):ℂ) • (X.fields.susy.spin z (actualRawWindowCore S e j v):H) =
      X.fields.susy.scaledRealCut z X.energy (show 0<e*(j+2) by positivity) (inv_pos.mpr he)
        (actualEnergyWindow S e j v) := by
  let E:=e*(j+2:ℝ)
  change _=(↑(Real.sqrt e⁻¹):ℂ) •
    (X.fields.susy.spin z (X.energy.core (show 0≤E from by positivity) (actualEnergyWindow S e j v)):H)
  have h : X.energy.core (show 0≤E from by positivity) (actualEnergyWindow S e j v)=
      actualRawWindowCore S e j v := by
    apply Subtype.ext
    change S.cut E (actualEnergyWindow S e j v)=_
    rw [actualEnergyWindow_core_coe e he.le j,← ContinuousLinearMap.mul_apply,
        actualEnergyWindow_inside S e E he.le j le_rfl]
  rw [h]

theorem actualRawEq13_spinVariation (e:ℕ→ℝ) (he:∀ n,0<e n) (F:ℕ→Module.End ℂ S.resolution.smooth)
    (d:ℕ) (h:ActualRawEq13 S e F d) (z:ℂ) (p:Bool) :
    ActualRawEq13 S e (actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) p F) (d+1) := by
  intro N
  obtain ⟨C,hC,hB⟩:=h N
  have hSpin:0≤spinCost z:=spinCost_nonneg z
  refine ⟨(4*spinCost z)*C,by positivity,fun n j k v=>?_⟩
  let en:=e n
  have hp:0<en:=he n
  let Q:=X.fields.susy.spin z
  let Wj:=actualEnergyWindow S en j
  let Wk:=actualEnergyWindow S en k
  let Rj:=X.fields.susy.scaledRealCut z X.energy (show 0<en*(j+2) by positivity) (inv_pos.mpr hp)
  let Rk:=X.fields.susy.scaledRealCut z X.energy (show 0<en*(k+2) by positivity) (inv_pos.mpr hp)
  let f:=F n
  let u:=actualRawWindowCore S en k v
  let t:ℂ:=↑(Real.sqrt en⁻¹)
  have h1 : Wj ((t • Q (f u):S.resolution.smooth):H)=Rj (Wj (f u)) := by
    rw [Submodule.coe_smul,map_smul]
    have hh := congrArg (fun w:S.resolution.smooth=>(w:H)) (actualSpin_windowCore_commute X z en hp j (f u))
    dsimp only at hh
    rw [actualEnergyWindow_core_coe en hp.le j] at hh
    change Wj (Q (f u))=(Q (actualRawWindowCore S en j (f u)):H) at hh
    rw [hh]
    exact actualSpin_window_cut X z en hp j (f u)
  have h2 : t • Q u=actualRawWindowCore S en k (Rk v) := by
    apply Subtype.ext
    change t • (Q u:H)=(actualRawWindowCore S en k (Rk v):H)
    rw [actualEnergyWindow_core_coe en hp.le k]
    let E:=en*(k+2:ℝ)
    change _=Wk (t • (Q (originalSmoothCut S E v):H))
    rw [map_smul]
    congr 1
    have hh:=congrArg (fun w:S.resolution.smooth=>(w:H))
      (actualSpin_windowCore_commute X z en hp k (originalSmoothCut S E v))
    dsimp only at hh
    rw [actualEnergyWindow_core_coe en hp.le k] at hh
    rw [hh]
    have heq : actualRawWindowCore S en k (originalSmoothCut S E v)=u := by
      apply Subtype.ext
      rw [actualEnergyWindow_core_coe en hp.le k,actualEnergyWindow_core_coe en hp.le k]
      change Wk (S.cut E v)=Wk v
      rw [← ContinuousLinearMap.mul_apply,actualEnergyWindow_inside_right S en E hp.le k le_rfl]
    rw [heq]
  have hRj : ‖Rj‖≤spinCost z*(j+2:ℝ) := by
    refine (X.fields.susy.realCut_bound z X.energy _ _).trans ?_
    rw [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    exact mul_le_mul_of_nonneg_left (by
      apply (Real.sqrt_le_iff).2
      constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) j]) (spinCost_nonneg z)
  have hRk : ‖Rk‖≤spinCost z*(k+2:ℝ) := by
    refine (X.fields.susy.realCut_bound z X.energy _ _).trans ?_
    rw [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    exact mul_le_mul_of_nonneg_left (by
      apply (Real.sqrt_le_iff).2
      constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) k]) (spinCost_nonneg z)
  let M:=C*(1+(j:ℝ)+k)^d/(1+|(j:ℝ)-k|)^N
  have hM : 0≤M:=by positivity
  have hh1 : ‖Rj (Wj (f u))‖≤spinCost z*(j+2)*M*‖v‖ := by
    exact (Rj.le_of_opNorm_le hRj _).trans ((mul_le_mul_of_nonneg_left (hB n j k v)
      (by positivity)).trans_eq (by ring))
  have hh2 : ‖Wj (f (actualRawWindowCore S en k (Rk v)))‖≤M*(spinCost z*(k+2)*‖v‖) :=
    (hB n j k (Rk v)).trans (mul_le_mul_of_nonneg_left (Rk.le_of_opNorm_le hRk _) hM)
  have ht : Wj ((t • f (Q u):S.resolution.smooth):H)=Wj (f (actualRawWindowCore S en k (Rk v))) := by
    rw [← map_smul,h2]
  have hsum : ‖Wj ((actualOriginalScaledVariation S (fun n=>(e n)⁻¹) Q p F n u):H)‖≤
      spinCost z*(j+2)*M*‖v‖+M*(spinCost z*(k+2)*‖v‖) := by
    cases p
    · change ‖Wj ((t • (Q (f u)-f (Q u)):S.resolution.smooth):H)‖≤_
      rw [smul_sub,Submodule.coe_sub,map_sub,h1,ht]
      exact (norm_sub_le _ _).trans (add_le_add hh1 hh2)
    · change ‖Wj ((t • (Q (f u)+f (Q u)):S.resolution.smooth):H)‖≤_
      rw [smul_add,Submodule.coe_add,map_add,h1,ht]
      exact (norm_add_le _ _).trans (add_le_add hh1 hh2)
  refine hsum.trans ?_
  have hJK : (j:ℝ)+2+((k:ℝ)+2)≤4*(1+(j:ℝ)+k):=by linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]
  calc
    _ = ((j:ℝ)+2+(k+2))*(spinCost z*M*‖v‖) := by ring
    _ ≤ 4*(1+(j:ℝ)+k)*(spinCost z*M*‖v‖) :=
      mul_le_mul_of_nonneg_right hJK (by positivity)
    _ = _ := by unfold M;rw [pow_succ];ring

#print axioms XuGap.ActualUltraPreHilbert.actualSpin_cutCore_commute
#print axioms XuGap.ActualUltraPreHilbert.actualSpin_windowCore_commute
#print axioms XuGap.ActualUltraPreHilbert.actualSpin_window_cut
#print axioms XuGap.ActualUltraPreHilbert.actualRawEq13_spinVariation
end ActualUltraPreHilbert
end XuGap
