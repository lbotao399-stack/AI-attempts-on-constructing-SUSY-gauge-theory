import B7ActualOldOriginalAPLocalMajorana432

/-! Exact common interior gauge-weight factor of literal original A and P
on the same physical finite link configuration. Only true seam faces are
retained in side-specific factors, without division by possibly zero
collar weights. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open LatticeGap LatticeDag.Periodic B7ActualOldOriginalP
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem actual_AP_embedded_interior (U:Config n)(x:Site n)(μ ν:Fin 4)
    (h:μ≠ν)(hμ:(coord x μ).val+1≠n)(hν:(coord x ν).val+1≠n):
    plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν=plaquette U x μ ν:=by
  rw [actual_embedded_plaquette_eq U x μ ν h]
  have hs:step x μ=1:=by simp [step,hμ]
  have ht:step x ν=1:=by simp [step,hν]
  simp only [embeddedSeamSign,hμ,hν,and_false,if_false,one_smul,physicalPlaquette,seamLink_eq,
    step_other x h,step_other x h.symm,hs,ht,mul_one]
  simpa only [plaquetteGroup,mul_inv_rev,mul_assoc] using plaquette_group_matrix U x μ ν

abbrev Face (n:ℕ):=Site n×Fin 4×Fin 4

def commonFace (p:Face n):Prop:=
  (coord p.1 p.2.1).val+1≠n ∧ (coord p.1 p.2.2).val+1≠n

def Aface (β:ℝ)(U:Config n)(p:Face n):ℝ:=
  if p.2.1<p.2.2 then plaquetteWeight β (plaquette U p.1 p.2.1 p.2.2) else 1

def Pface (β:ℝ)(U:Config n)(p:Face n):ℝ:=
  if p.2.1<p.2.2 then plaquetteWeight β (plaquette (Magnetic.lift U) (Magnetic.embed p.1) p.2.1 p.2.2) else 1

theorem actual_AP_commonFace (β:ℝ)(U:Config n)(p:Face n)(h:commonFace p):
    Pface β U p=Aface β U p:=by
  classical
  unfold Pface Aface
  by_cases hh:p.2.1<p.2.2
  · rw [if_pos hh,if_pos hh,actual_AP_embedded_interior U p.1 p.2.1 p.2.2 hh.ne h.1 h.2]
  · simp [hh]

def commonGaugeBulk (β:ℝ)(U:Config n):ℝ:=by
  classical
  exact ∏ p:Face n,if commonFace p then Aface β U p else 1

def AseamGauge (β:ℝ)(U:Config n):ℝ:=by
  classical
  exact ∏ p:Face n,if commonFace p then 1 else Aface β U p

def PseamGauge (β:ℝ)(U:Config n):ℝ:=by
  classical
  exact ∏ p:Face n,if commonFace p then 1 else Pface β U p

theorem actual_A_gaugeDensity_factor (β:ℝ)(U:Config n):
    gaugeDensity β U=commonGaugeBulk β U*AseamGauge β U:=by
  classical
  rw [commonGaugeBulk,AseamGauge,←Finset.prod_mul_distrib]
  have he:gaugeDensity β U=∏p:Face n,Aface β U p:=by simp only [gaugeDensity,Aface,Fintype.prod_prod_type]
  rw [he]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h:commonFace p <;> simp [h,Aface]

theorem actual_P_gaugeDensity_factor (β:ℝ)(U:Config n):
    Magnetic.gaugeDensity β U=commonGaugeBulk β U*PseamGauge β U:=by
  classical
  rw [commonGaugeBulk,PseamGauge,←Finset.prod_mul_distrib]
  have he:Magnetic.gaugeDensity β U=∏p:Face n,Pface β U p:=by simp only [Magnetic.gaugeDensity,Pface,Fintype.prod_prod_type]
  rw [he]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h:commonFace p
  · simp only [h,if_true,mul_one]
    exact actual_AP_commonFace β U p h
  · simp [h,Pface]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_gaugeDensity_factor
#print axioms B7ActualOldOriginalObsGauge.actual_P_gaugeDensity_factor
