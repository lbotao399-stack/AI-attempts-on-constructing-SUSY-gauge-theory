import XuGap.OriginalU06OriginCut851

/-! The point form's exact heat sandwich returns the original OS
matrix, not merely another compatible point form. -/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)

omit [CompleteSpace H] in
theorem originalU06Inverse_extra851 {t s e:ℝ} (ht:0≤t) (hs:0≤s) (he:0≤e):
    S.read (originalWordHeatSymbol851 (t+s))*originalU06Inverse851 S t e=
      S.cut e*S.read (originalWordHeatSymbol851 s):=by
  unfold JointSpectrum.cut originalU06Inverse851
  rw [←S.mul (originalWordHeatBounded851 (by positivity)) (originalU06InverseBounded851 ht he),
    ←S.mul (energySymbol_bounded e) (originalWordHeatBounded851 hs)]
  congr 1
  funext p
  by_cases hp:p.1≤e
  · simp only [energySymbol,hp,if_true,one_mul,originalU06InverseSymbol851,
      originalWordHeatSymbol851,←Complex.ofReal_mul,←Real.exp_add]
    congr 2
    ring
  · simp [energySymbol,originalU06InverseSymbol851,hp]

omit [CompleteSpace H] in
theorem originalU06Inverse_extraComm851 {t s e:ℝ} (ht:0≤t) (hs:0≤s) (he:0≤e):
    originalU06Inverse851 S t e*S.read (originalWordHeatSymbol851 (t+s))=
      S.read (originalWordHeatSymbol851 s)*S.cut e:=by
  unfold JointSpectrum.cut originalU06Inverse851
  rw [←S.mul (originalU06InverseBounded851 ht he) (originalWordHeatBounded851 (by positivity)),
    ←S.mul (originalWordHeatBounded851 hs) (energySymbol_bounded e)]
  simp_rw [mul_comm (originalU06InverseSymbol851 t e _),mul_comm (originalWordHeatSymbol851 s _)]
  rw [S.mul (originalWordHeatBounded851 (by positivity)) (originalU06InverseBounded851 ht he),
    S.mul (energySymbol_bounded e) (originalWordHeatBounded851 hs)]
  exact originalU06Inverse_extra851 (S:=S) ht hs he

omit [CompleteSpace H] in
theorem originalU06HeatSharp_restore851 (n:ℕ) {t:ℝ} (ht:originalU06Height851 n≤t):
    S.read (originalWordHeatSymbol851 t)*originalU06SharpCut851 S M n*
      S.read (originalWordHeatSymbol851 t)=S.cut (1+(n:ℝ))*M.matrix t*S.cut (1+(n:ℝ)):=by
  let a:=originalU06Height851 n
  let s:=t-a
  let e:ℝ:=1+(n:ℝ)
  have ha:0<a:=originalU06Height_positive851 n
  have hs:0≤s:=sub_nonneg.mpr ht
  have he:0≤e:=by unfold e;positivity
  have htime:a+s=t:=by unfold s;ring
  have hL:=originalU06Inverse_extra851 (S:=S) ha.le hs he
  have hR:=originalU06Inverse_extraComm851 (S:=S) ha.le hs he
  rw [htime] at hL hR
  have hM:=M.compatibility a s ha hs
  rw [htime] at hM
  change S.read (originalWordHeatSymbol851 t)*
    (originalU06Inverse851 S a e*M.matrix a*originalU06Inverse851 S a e)*
    S.read (originalWordHeatSymbol851 t)=_
  rw [←mul_assoc (S.read (originalWordHeatSymbol851 t)) (originalU06Inverse851 S a e*M.matrix a),
    ←mul_assoc,mul_assoc (S.read (originalWordHeatSymbol851 t)*originalU06Inverse851 S a e*M.matrix a),
    hL,hR,hM]
  simp only [mul_assoc]
  rfl

omit [CompleteSpace H] in
theorem originalU06Heat_self851 {t:ℝ} (ht:0≤t) (u v:H):
    ⟪S.read (originalWordHeatSymbol851 t) u,v⟫_ℂ=
       ⟪u,S.read (originalWordHeatSymbol851 t) v⟫_ℂ:=by
  have h:=S.starLaw (originalWordHeatBounded851 ht) u v
  have hs:(fun p=>star (originalWordHeatSymbol851 t p))=originalWordHeatSymbol851 t:=by
    funext p
    change star ((Real.exp (-t*max p.1 0):ℝ):ℂ)=_
    exact Complex.conj_ofReal _
  rwa [hs] at h

omit [CompleteSpace H] in
theorem originalU06Origin_heat851 {t:ℝ} (ht:0<t) (u v:H):
    originalU06Origin851 M (originalWordHeatMap851 S ht u) (originalWordHeatMap851 S ht v)=
      ⟪u,M.matrix t v⟫_ℂ:=by
  have h:=originalU06Origin_limit851 M (originalWordHeatMap851 S ht u) (originalWordHeatMap851 S ht v)
  have hHeight:Tendsto originalU06Height851 atTop (𝓝 0):=by
    change Tendsto (fun n:ℕ=>1/(1+(n:ℝ))) atTop (𝓝 0)
    simpa [add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hh:∀ᶠ n in atTop, originalU06Height851 n≤t:=
    hHeight.eventually (eventually_le_nhds ht)
  have hu: Tendsto (fun n:ℕ=>S.cut (1+(n:ℝ)) u) atTop (𝓝 u):=by
    have h:=S.cut_tendsto u
    have k:Tendsto (fun n:ℕ=>n+1) atTop atTop:=tendsto_add_atTop_nat 1
    simpa [Function.comp_def,Nat.cast_add,Nat.cast_one,add_comm] using h.comp k
  have hv: Tendsto (fun n:ℕ=>S.cut (1+(n:ℝ)) v) atTop (𝓝 v):=by
    have h:=S.cut_tendsto v
    have k:Tendsto (fun n:ℕ=>n+1) atTop atTop:=tendsto_add_atTop_nat 1
    simpa [Function.comp_def,Nat.cast_add,Nat.cast_one,add_comm] using h.comp k
  have hM:Tendsto (fun n:ℕ=>⟪S.cut (1+(n:ℝ)) u,M.matrix t (S.cut (1+(n:ℝ)) v)⟫_ℂ) atTop (𝓝 ⟪u,M.matrix t v⟫_ℂ):=
    hu.inner ((M.matrix t).continuous.continuousAt.tendsto.comp hv)
  apply tendsto_nhds_unique h
  refine hM.congr' ?_
  filter_upwards [hh] with n hn
  change ⟪S.cut (1+(n:ℝ)) u,M.matrix t (S.cut (1+(n:ℝ)) v)⟫_ℂ=
    ⟪S.read (originalWordHeatSymbol851 t) u,
      originalU06SharpCut851 S M n (S.read (originalWordHeatSymbol851 t) v)⟫_ℂ
  rw [(S.cut_band _).hermitian,originalU06Heat_self851 ht.le,
    ←ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply,
    ←ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply,
    originalU06HeatSharp_restore851 M n hn]

#print axioms XuGap.NativeSchwartz.originalU06Inverse_extra851
#print axioms XuGap.NativeSchwartz.originalU06HeatSharp_restore851
#print axioms XuGap.NativeSchwartz.originalU06Origin_heat851
end XuGap.NativeSchwartz
