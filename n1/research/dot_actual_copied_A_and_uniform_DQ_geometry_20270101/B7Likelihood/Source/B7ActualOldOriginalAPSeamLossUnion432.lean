import B7ActualOldOriginalAPSeamSupportEvents432

/-! Exact actual discarded support bound by a finite surface union of
opposite original collar-zero events under each own physical law. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def seamLossSum (w:Config n→ℝ)(f:Face n→Config n→ℝ):ℝ:=by
  classical
  exact ∑ p:{p:Face n//activeSeam n p},∫U in {U|f p.1 U=0},w U ∂linkMeasure n

theorem seamLossSum_bound (β:ℝ)(w:Config n→ℝ)(f:Face n→Config n→ℝ)
    (hw:Continuous w)(hw0:∀U,0≤w U)(hf:∀p,Continuous (f p))
    (hb:∀U,w U≠0→U∉commonAdmission β→∃p:{p:Face n//activeSeam n p},f p.1 U=0):
    (∫U in (commonAdmission β)ᶜ,w U ∂linkMeasure n)≤seamLossSum w f:=by
  classical
  letI:IsFiniteMeasure (linkMeasure n):=by unfold linkMeasure;infer_instance
  let T:={p:Face n//activeSeam n p}
  let S:=(commonAdmission (n:=n) β)ᶜ
  let E:=fun p:T=>{U|f p.1 U=0}
  have hS:MeasurableSet S:=(commonAdmission_meas β).compl
  have hE:∀p:T,MeasurableSet (E p):=fun p=>(isClosed_eq (hf p.1) continuous_const).measurableSet
  have hi:Integrable w (linkMeasure n):=hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp:∀U,S.indicator w U≤∑ p:T,(E p).indicator w U:=by
    intro U
    have hn:∀p:T,0≤(E p).indicator w U:=fun p=>Set.indicator_nonneg (fun _ _=>hw0 _) _
    by_cases hU:U∈S
    · rw [Set.indicator_of_mem hU]
      by_cases hz:w U=0
      · rw [hz];exact Finset.sum_nonneg (fun p _=>hn p)
      · obtain ⟨p,hp⟩:=hb U hz hU
        have hmem:U∈E p:=hp
        calc
          _=(E p).indicator w U:=(Set.indicator_of_mem hmem _).symm
          _≤_:=Finset.single_le_sum (fun q _=>hn q) (Finset.mem_univ p)
    · rw [Set.indicator_of_notMem hU];exact Finset.sum_nonneg (fun p _=>hn p)
  have hin:Integrable (fun U=>∑p:T,(E p).indicator w U) (linkMeasure n):=
    integrable_finsetSum _ (fun p _=>hi.indicator (hE p))
  rw [←integral_indicator hS]
  calc
    _≤∫U,∑ p:T,(E p).indicator w U ∂linkMeasure n:=integral_mono (hi.indicator hS) hin hp
    _=_:=by
      rw [integral_finsetSum _ (fun p _=>hi.indicator (hE p))]
      unfold seamLossSum
      apply Finset.sum_congr rfl
      intro p _
      exact integral_indicator (hE p)

theorem actual_A_discarded_seam_union (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):
    (∫U in (commonAdmission β)ᶜ,Alaw β m U ∂linkMeasure g.n)≤seamLossSum (n:=g.n) (Alaw β m) (fun p U=>Pface β U p):=
  seamLossSum_bound β _ _ (Alaw_continuous β m) (fun U=>Alaw_nonneg g β m U hm hm1)
    (actual_Pface_continuous β) (actual_A_outside_common_has_Pseam_zero β m)

theorem actual_P_discarded_seam_union (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):
    (∫U in (commonAdmission β)ᶜ,Plaw β m U ∂linkMeasure g.n)≤seamLossSum (n:=g.n) (Plaw β m) (fun p U=>Aface β U p):=
  seamLossSum_bound β _ _ (Plaw_continuous β m) (fun U=>Plaw_nonneg g β m U hm hm1)
    (actual_Aface_continuous β) (actual_P_outside_common_has_Aseam_zero β m)

theorem seamLossSum_surface_bound (w:Config n→ℝ)(f:Face n→Config n→ℝ)(δ:ℝ)(hδ:0≤δ)
    (hb:∀p:{p:Face n//activeSeam n p},(∫U in {U|f p.1 U=0},w U ∂linkMeasure n)≤δ):
    seamLossSum w f≤(12*n^3:ℝ)*δ:=by
  classical
  have hcard:Fintype.card {p:Face n//activeSeam n p}≤12*n^3:=by
    convert activeSeam_card_le n using 1
    exact congrArg (fun i:Fintype {p:Face n//activeSeam n p}=>@Fintype.card _ i) (Subsingleton.elim _ _)
  unfold seamLossSum
  calc
    _≤∑ _p:{p:Face n//activeSeam n p},δ:=Finset.sum_le_sum (fun p _=>hb p)
    _=(Fintype.card {p:Face n//activeSeam n p}:ℝ)*δ:=by simp
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hδ
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_discarded_seam_union
#print axioms B7ActualOldOriginalObsGauge.actual_P_discarded_seam_union
#print axioms B7ActualOldOriginalObsGauge.seamLossSum_surface_bound
