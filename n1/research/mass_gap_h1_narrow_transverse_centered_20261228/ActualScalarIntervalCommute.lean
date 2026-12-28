import XuGap.ActualContinuousScalarCommute
noncomputable section
open Filter Topology MeasureTheory
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H) {s:Set ℝ} [CompactSpace s] (m:FourMomentum→s) (hm:Measurable m)
def actualScalarIntervalTest (a b:ℝ) (n:ℕ):C(s,ℝ) where
  toFun x:=max 0 (1-(n:ℝ)*max 0 (max (a-(x:ℝ)) ((x:ℝ)-b)))
  continuous_toFun:=by fun_prop

omit [CompactSpace s] in
theorem actualScalarIntervalTest_bound (a b:ℝ) (n:ℕ) (x:s):
    0≤actualScalarIntervalTest a b n x ∧ actualScalarIntervalTest a b n x≤1:=by
  change 0≤max 0 (1-(n:ℝ)*max 0 (max (a-(x:ℝ)) ((x:ℝ)-b))) ∧ _≤_
  exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩

def actualScalarIntervalSymbol (a b:ℝ) (p:FourMomentum):ℂ:=
  if a≤(m p:ℝ) ∧ (m p:ℝ)≤b then 1 else 0
omit [CompactSpace s] in
include hm in
theorem actualScalarInterval_bounded (a b:ℝ):BoundedSymbol (actualScalarIntervalSymbol m a b):=by
  refine ⟨?_,1,fun p=>?_⟩
  · unfold actualScalarIntervalSymbol
    exact Measurable.ite ((measurableSet_le measurable_const (measurable_subtype_coe.comp hm)).inter
      (measurableSet_le (measurable_subtype_coe.comp hm) measurable_const)) measurable_const measurable_const
  · unfold actualScalarIntervalSymbol;split <;> simp

omit [CompactSpace s] in
theorem actualScalarInterval_point (a b:ℝ) (p:FourMomentum):
    Tendsto (fun n:ℕ=>(↑(actualScalarIntervalTest a b n (m p)):ℂ)) atTop
      (𝓝 (actualScalarIntervalSymbol m a b p)):=by
  let x:ℝ:=m p
  by_cases h:a≤x ∧ x≤b
  · have h0:max 0 (max (a-x) (x-b))=0:=max_eq_left (max_le (sub_nonpos.mpr h.1) (sub_nonpos.mpr h.2))
    have he (n:ℕ):actualScalarIntervalTest a b n (m p)=1:=by
      change max 0 (1-(n:ℝ)*max 0 (max (a-x) (x-b)))=1
      rw [h0,mul_zero,sub_zero,max_eq_right zero_le_one]
    have hh:a≤(m p:ℝ)∧(m p:ℝ)≤b:=h
    simpa only [he,actualScalarIntervalSymbol,if_pos hh,Complex.ofReal_one] using
      (show Tendsto (fun _ :ℕ=>(1:ℂ)) atTop (𝓝 1) from tendsto_const_nhds)
  · have h0:0<max 0 (max (a-x) (x-b)):=by
      push_neg at h
      by_cases ha:a≤x
      · exact lt_of_lt_of_le (sub_pos.mpr (h ha)) ((le_max_right _ _).trans (le_max_right _ _))
      · exact lt_of_lt_of_le (sub_pos.mpr (lt_of_not_ge ha)) ((le_max_left _ _).trans (le_max_right _ _))
    obtain ⟨N,hN⟩:=exists_nat_ge (1/max 0 (max (a-x) (x-b)))
    have he:∀ᶠ n:ℕ in atTop,actualScalarIntervalTest a b n (m p)=0:=by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hh:1≤(n:ℝ)*max 0 (max (a-x) (x-b)):=
        (div_le_iff₀ h0).1 (hN.trans (by exact_mod_cast hn))
      change max 0 (1-(n:ℝ)*max 0 (max (a-x) (x-b)))=0
      exact max_eq_left (sub_nonpos.mpr hh)
    have htarget:actualScalarIntervalSymbol m a b p=0:=if_neg h
    rw [htarget]
    exact tendsto_const_nhds.congr' (he.mono fun n hn=>by simp [hn])

include hm in
theorem actualScalarInterval_commute (B:H→L[ℂ] H)
    (hB:Commute B (S.read (fun p=>(↑((m p:ℝ)):ℂ)))) (a b:ℝ):
    Commute B (S.read (actualScalarIntervalSymbol m a b)):=by
  have h (v:H):Tendsto (fun n:ℕ=>actualContinuousScalarRead S m (actualScalarIntervalTest a b n) v)
      atTop (𝓝 (S.read (actualScalarIntervalSymbol m a b) v)):=by
    apply S.strong (fun n p=>(↑(actualScalarIntervalTest a b n (m p)):ℂ)) _ 
      (fun n=>actualContinuousScalar_bounded m hm _) (actualScalarInterval_bounded m hm a b) (K:=2)
    · intro n p
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real,Real.norm_of_nonneg (actualScalarIntervalTest_bound a b n (m p)).1]
      have hc:‖actualScalarIntervalSymbol m a b p‖≤1:=by unfold actualScalarIntervalSymbol;split <;> simp
      linarith [(actualScalarIntervalTest_bound a b n (m p)).2]
    · exact actualScalarInterval_point m a b
  apply ContinuousLinearMap.ext
  intro v
  change B (S.read (actualScalarIntervalSymbol m a b) v)=S.read (actualScalarIntervalSymbol m a b) (B v)
  apply tendsto_nhds_unique ((B.continuous.continuousAt.tendsto.comp (h v)).congr' ?_) (h (B v))
  exact Eventually.of_forall fun n=>DFunLike.congr_fun (actualContinuousScalar_commute S m hm B hB (actualScalarIntervalTest a b n)).eq v

#print axioms XuGap.actualScalarIntervalTest_bound
#print axioms XuGap.actualScalarInterval_bounded
#print axioms XuGap.actualScalarInterval_point
#print axioms XuGap.actualScalarInterval_commute
end XuGap
