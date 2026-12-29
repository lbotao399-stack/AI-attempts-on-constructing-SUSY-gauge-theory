import XuGap.ActualStationaryForceChain948

/-! Differentiate the SAME actual stationary derivative a second
time, keeping Taylor normalization v''(0)=2 v2 and all mixed
force Hessian orders. The true inverse source v2 is derived. -/
noncomputable section
namespace XuGap.ActualStationaryForceSecondChain948
open Filter Topology Set
open XuGap.ActualStationaryForceJets948 XuGap.ActualStationaryForceChain948
variable {E B F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem first_derivative_path_zero (force:B×E→F) (b:B) (v vp:ℝ→E)
    (A:ℝ→((B×E)→L[ℝ]F)) (r:ℝ) (hr:0<r)
    (hF:∀ t∈Ioo (-r) r,HasFDerivAt force (A t) (t•b,v t))
    (hv:∀ t∈Ioo (-r) r,HasDerivAt v (vp t) t)
    (hz:∀ t∈Ioo (-r) r,force (t•b,v t)=0):
    ∀ᶠ t in 𝓝 (0:ℝ),A t (b,vp t)=0 := by
  have h0:(0:ℝ)∈Ioo (-r) r:=⟨by linarith,hr⟩
  filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
  have he : ∀ᶠ s in 𝓝 t,s∈Ioo (-r) r := Ioo_mem_nhds ht.1 ht.2
  exact force_path_derivative force b v t (vp t) (A t) (hF t ht) (hv t ht) (he.mono (fun s hs=>hz s hs))

theorem original_second (force:B×E→F) (J:ForceJets (E:=E) (B:=B) (F:=F))
    (b:B) (v vp:ℝ→E) (A:ℝ→((B×E)→L[ℝ]F)) (r:ℝ) (hr:0<r)
    (v1 v2:E) (A1:(B×E)→L[ℝ]F)
    (hF:∀ t∈Ioo (-r) r,HasFDerivAt force (A t) (t•b,v t))
    (hv:∀ t∈Ioo (-r) r,HasDerivAt v (vp t) t)
    (hz:∀ t∈Ioo (-r) r,force (t•b,v t)=0)
    (hv1:vp 0=v1) (hv2:HasDerivAt vp ((2:ℝ)•v2) 0)
    (hA1:HasDerivAt A A1 0)
    (hA0:∀ w z,A 0 (w,z)=J.K z+J.coarse w)
    (hQuad:A1 (b,v1)=(2:ℝ)•quadratic J v1 b):
    v1=first J b ∧ v2=second J b := by
  have he0 : ∀ᶠ s in 𝓝 (0:ℝ),s∈Ioo (-r) r:=Ioo_mem_nhds (by linarith) hr
  have hz0:∀ᶠ s in 𝓝 (0:ℝ),force (s•b,v s)=0:=he0.mono (fun t ht=>hz t ht)
  have h0:(0:ℝ)∈Ioo (-r) r:=⟨by linarith,hr⟩
  have hv0:=hv 0 h0
  rw [hv1] at hv0
  have hfirst:=force_path_derivative force b v 0 v1 (A 0) (hF 0 h0) hv0 hz0
  rw [hA0] at hfirst
  have hp:HasDerivAt (fun t:ℝ=>(b,vp t)) ((0:B),(2:ℝ)•v2) 0:=
    (hasDerivAt_const (0:ℝ) b).prodMk hv2
  have hc : HasDerivAt (fun t:ℝ=>A t (b,vp t)) (A1 (b,vp 0)+A 0 ((0:B),(2:ℝ)•v2)) 0 := hA1.clm_apply hp
  have he:=derivative_of_zero _ _ _ hc (first_derivative_path_zero force b v vp A r hr hF hv hz)
  rw [hv1,hQuad,hA0,map_zero,add_zero,map_smul] at he
  have hsecond:J.K v2+quadratic J v1 b=0:=by
    have e:(2:ℝ)•(J.K v2+quadratic J v1 b)=0:=by
      rw [smul_add,add_comm]
      exact he
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  exact actual_force J b v1 v2 hfirst hsecond

end XuGap.ActualStationaryForceSecondChain948
end

#print axioms XuGap.ActualStationaryForceSecondChain948.first_derivative_path_zero
#print axioms XuGap.ActualStationaryForceSecondChain948.original_second
