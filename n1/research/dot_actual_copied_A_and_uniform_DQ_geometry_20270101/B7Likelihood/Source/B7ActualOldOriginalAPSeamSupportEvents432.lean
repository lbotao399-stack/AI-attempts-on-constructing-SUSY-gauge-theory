import B7ActualOldOriginalAPCommonLikelihoodRatio432

/-! Actual one-sided discarded mass can only arise from an opposite seam
face with vanishing original collar. The number of candidate faces is
surface-order, not a full-volume union. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01 LatticeGap MeasureTheory
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actual_A_nonzero_ne_allFaces (β:ℝ)(U:Config n)(h:gaugeDensity β U≠0)(p:Face n):Aface β U p≠0:=by
  classical
  have he:gaugeDensity β U=∏ q:Face n,Aface β U q:=by simp only [gaugeDensity,Aface,Fintype.prod_prod_type]
  rw [he] at h
  exact (Finset.prod_ne_zero_iff.mp h) p (Finset.mem_univ p)

theorem actual_P_nonzero_ne_allFaces (β:ℝ)(U:Config n)(h:Magnetic.gaugeDensity β U≠0)(p:Face n):Pface β U p≠0:=by
  classical
  have he:Magnetic.gaugeDensity β U=∏ q:Face n,Pface β U q:=by simp only [Magnetic.gaugeDensity,Pface,Fintype.prod_prod_type]
  rw [he] at h
  exact (Finset.prod_ne_zero_iff.mp h) p (Finset.mem_univ p)

theorem actual_A_outside_common_has_Pseam_zero (β m:ℝ)(U:Config n)(ha:Alaw β m U≠0)(h:U∉commonAdmission β):
    ∃p:{p:Face n//activeSeam n p},Pface β U p.1=0:=by
  classical
  have hA:gaugeDensity β U≠0:=fun h0=>ha (Alaw_zero_of_outside β m U h0)
  have hP:Magnetic.gaugeDensity β U=0:=not_not.mp (fun h0=>h ⟨hA,h0⟩)
  have he:Magnetic.gaugeDensity β U=∏ q:Face n,Pface β U q:=by simp only [Magnetic.gaugeDensity,Pface,Fintype.prod_prod_type]
  rw [he,Finset.prod_eq_zero_iff] at hP
  obtain ⟨p,_,hp⟩:=hP
  have ho:p.2.1<p.2.2:=by by_contra hc; simp [Pface,hc] at hp
  have hn:¬commonFace p:=by
    intro hc
    exact actual_A_nonzero_ne_allFaces β U hA p ((actual_AP_commonFace β U p hc).symm.trans hp)
  exact ⟨⟨p,ho,hn⟩,hp⟩

theorem actual_P_outside_common_has_Aseam_zero (β m:ℝ)(U:Config n)(hp:Plaw β m U≠0)(h:U∉commonAdmission β):
    ∃p:{p:Face n//activeSeam n p},Aface β U p.1=0:=by
  classical
  have hP:Magnetic.gaugeDensity β U≠0:=fun h0=>hp (Plaw_zero_of_outside β m U h0)
  have hA:gaugeDensity β U=0:=not_not.mp (fun h0=>h ⟨h0,hP⟩)
  have he:gaugeDensity β U=∏ q:Face n,Aface β U q:=by simp only [gaugeDensity,Aface,Fintype.prod_prod_type]
  rw [he,Finset.prod_eq_zero_iff] at hA
  obtain ⟨p,_,hp⟩:=hA
  have ho:p.2.1<p.2.2:=by by_contra hc;simp [Aface,hc] at hp
  have hn:¬commonFace p:=by
    intro hc
    exact actual_P_nonzero_ne_allFaces β U hP p ((actual_AP_commonFace β U p hc).trans hp)
  exact ⟨⟨p,ho,hn⟩,hp⟩

theorem actual_Aface_continuous (β:ℝ)(p:Face n):Continuous (fun U:Config n=>Aface β U p):=by
  unfold Aface;by_cases h:p.2.1<p.2.2
  · simp only [if_pos h,plaquetteWeight]
    have hc:=plaquette_continuous p.1 p.2.1 p.2.2
    exact (Real.continuous_exp.comp (continuous_const.mul (traceReal_continuous.comp hc))).mul (collar_continuous.comp hc)
  · simp only [if_neg h];exact continuous_const

theorem actual_Pface_continuous (β:ℝ)(p:Face n):Continuous (fun U:Config n=>Pface β U p):=by
  unfold Pface;by_cases h:p.2.1<p.2.2
  · simp only [if_pos h,plaquetteWeight]
    have hc:=(plaquette_continuous (Magnetic.embed p.1) p.2.1 p.2.2).comp (LatticeDag.Periodic.lift_continuous (n:=n))
    exact (Real.continuous_exp.comp (continuous_const.mul (traceReal_continuous.comp hc))).mul (collar_continuous.comp hc)
  · simp only [if_neg h];exact continuous_const
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_outside_common_has_Pseam_zero
#print axioms B7ActualOldOriginalObsGauge.actual_P_outside_common_has_Aseam_zero
