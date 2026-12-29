import XuGap.OriginalU11HeatGraph851

/-! Original Operators (1): recover the exact sharp physical cut
matrix of a field from its compatible positive-time OS heat form.
No point-form or real-time field operator is assumed. -/
noncomputable section
open MeasureTheory
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)

def originalU06InverseSymbol851 (t e:ℝ) (p:FourMomentum):ℂ :=
  if p.1≤e then Real.exp (t*max p.1 0) else 0

theorem originalU06InverseCost851 {t e:ℝ} (ht:0≤t) (he:0≤e) (p:FourMomentum):
    ‖originalU06InverseSymbol851 t e p‖≤Real.exp (t*e):=by
  unfold originalU06InverseSymbol851
  split_ifs with hp
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le hp he) ht)
  · simpa using Real.exp_nonneg (t*e)

theorem originalU06InverseBounded851 {t e:ℝ} (ht:0≤t) (he:0≤e):
    BoundedSymbol (originalU06InverseSymbol851 t e):=by
  refine ⟨?_,Real.exp (t*e),originalU06InverseCost851 ht he⟩
  unfold originalU06InverseSymbol851
  apply Measurable.ite (measurableSet_le measurable_fst measurable_const)
  · apply Continuous.measurable
    fun_prop
  · exact measurable_const

def originalU06Inverse851 (t e:ℝ):H→L[ℂ]H :=
  S.read (originalU06InverseSymbol851 t e)

theorem originalU06Inverse_norm851 {t e:ℝ} (ht:0≤t) (he:0≤e):
    ‖originalU06Inverse851 S t e‖≤Real.exp (t*e):=
  S.cost (originalU06InverseBounded851 ht he) _ (originalU06InverseCost851 ht he)

theorem originalU06Inverse_heat851 {t s e:ℝ} (ht:0≤t) (hs:0≤s) (he:0≤e)
    (_hts:s≤t):
    originalU06Inverse851 S t e*S.read (originalWordHeatSymbol851 s)=
      originalU06Inverse851 S (t-s) e:=by
  unfold originalU06Inverse851
  rw [←S.mul (originalU06InverseBounded851 ht he) (originalWordHeatBounded851 hs)]
  congr 1
  funext p
  by_cases hp:p.1≤e
  · simp only [originalU06InverseSymbol851,hp,if_true,originalWordHeatSymbol851,
      ←Complex.ofReal_mul,←Real.exp_add]
    congr 2
    ring
  · simp [originalU06InverseSymbol851,hp]

theorem originalU06Inverse_heatComm851 {t s e:ℝ} (ht:0≤t) (hs:0≤s) (he:0≤e)
    (hts:s≤t):
    S.read (originalWordHeatSymbol851 s)*originalU06Inverse851 S t e=
      originalU06Inverse851 S (t-s) e:=by
  unfold originalU06Inverse851
  rw [←S.mul (originalWordHeatBounded851 hs) (originalU06InverseBounded851 ht he)]
  rw [show (fun p=>originalWordHeatSymbol851 s p*originalU06InverseSymbol851 t e p)=
      (fun p=>originalU06InverseSymbol851 t e p*originalWordHeatSymbol851 s p) from
      funext fun p=>mul_comm _ _]
  rw [S.mul (originalU06InverseBounded851 ht he) (originalWordHeatBounded851 hs)]
  exact originalU06Inverse_heat851 S ht hs he hts

theorem originalU06Inverse_cut851 {t e f:ℝ} (ht:0≤t) (_he:0≤e) (hf:0≤f)
    (hef:e≤f):S.cut e*originalU06Inverse851 S t f=originalU06Inverse851 S t e:=by
  unfold JointSpectrum.cut originalU06Inverse851
  rw [←S.mul (energySymbol_bounded e) (originalU06InverseBounded851 ht hf)]
  congr 1
  funext p
  by_cases hp:p.1≤e
  · simp [energySymbol,originalU06InverseSymbol851,hp,hp.trans hef]
  · simp [energySymbol,originalU06InverseSymbol851,hp]

theorem originalU06Inverse_cutComm851 {t e f:ℝ} (ht:0≤t) (he:0≤e) (hf:0≤f)
    (hef:e≤f):originalU06Inverse851 S t f*S.cut e=originalU06Inverse851 S t e:=by
  unfold JointSpectrum.cut originalU06Inverse851
  rw [←S.mul (originalU06InverseBounded851 ht hf) (energySymbol_bounded e)]
  rw [show (fun p=>originalU06InverseSymbol851 t f p*energySymbol e p)=
      (fun p=>energySymbol e p*originalU06InverseSymbol851 t f p) from
      funext fun p=>mul_comm _ _]
  rw [S.mul (energySymbol_bounded e) (originalU06InverseBounded851 ht hf)]
  exact originalU06Inverse_cut851 S ht he hf hef

#print axioms XuGap.NativeSchwartz.originalU06InverseCost851
#print axioms XuGap.NativeSchwartz.originalU06InverseBounded851
#print axioms XuGap.NativeSchwartz.originalU06Inverse_norm851
#print axioms XuGap.NativeSchwartz.originalU06Inverse_heat851
#print axioms XuGap.NativeSchwartz.originalU06Inverse_heatComm851
#print axioms XuGap.NativeSchwartz.originalU06Inverse_cut851
#print axioms XuGap.NativeSchwartz.originalU06Inverse_cutComm851
end XuGap.NativeSchwartz
