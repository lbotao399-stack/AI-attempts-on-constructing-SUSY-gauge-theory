import XuGap.ActualNativeComplexAway
import XuGap.ActualNativeComplexHolomorphic
import XuGap.ActualNativeCenteredReduction
namespace XuGap.ActualNativeAwaySlice
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAliasSum XuGap.ActualNativeComplexCone
open XuGap.ActualNativeComplexWilson XuGap.ActualNativeComplexFilled
open XuGap.ActualNativeComplexPrincipalLocal XuGap.ActualNativeComplexAway
open XuGap.ActualNativePuncturedPeriodic XuGap.ActualNativeCenteredReduction
open XuGap.ActualNativeComplexHolomorphic
open XuGap.NativeActualSmoothBand947 XuGap.NativeSmoothBandRealDenom947

theorem fullGraph_split (k:ℕ) (p:Fin 4→ℂ) (i:Fin 4):
    fullGraph k p i=rawTerm k (q0 k p) i+npVector k p i:=by
  unfold fullGraph npVector q0 rawTerm
  rw [←Finset.sum_erase_add _ _ (centeredAliases_zero k),add_comm]

theorem fullGraph_bound (k:ℕ) (p:Fin 4→ℂ) (r:ℝ) (hr:0<r)
    (hR:r≤‖fun j:Fin 4=>(p j).re‖)
    (hp:∀ i,|(p i).re|≤Real.pi)
    (him:∀ i,|(p i).im|≤coneWidth*r) (i:Fin 4):
    ‖fullGraph k p i‖≤npBound+boxB^32*(2*Real.exp 1*Real.pi^2/r):=by
  have hRp:‖fun j:Fin 4=>(p j).re‖≤Real.pi:=(pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun i=>by simpa [Real.norm_eq_abs] using hp i)
  have hi:∀ j,|(p j).im|≤Real.pi*coneWidth:=fun j=>(him j).trans
    (by rw [mul_comm Real.pi];exact mul_le_mul_of_nonneg_left (hR.trans hRp) coneWidth_pos.le)
  rw [fullGraph_split]
  exact (norm_add_le _ _).trans (by
    rw [add_comm npBound]
    exact add_le_add (principal_raw_bound k p r hr hR hp him i) (npVector_bound k p hp hi i))

theorem all_alias_cone (k:ℕ) (p:Fin 4→ℂ) (r0:ℝ) (hr:0<r0)
    (hR:r0≤‖fun j:Fin 4=>(p j).re‖)
    (hp:∀ i,|(p i).re|≤Real.pi)
    (him:∀ i,|(p i).im|≤coneWidth*r0)
    (r:Alias) (hrA:r∈centeredAliases k):
    (∀ j,|(complexAliasArg (2*k+1) p r j).im|≤uniformWidth)∧
    denom (complexAliasArg (2*k+1) p r)≠0:=by
  let M:ℕ:=2*k+1
  let q:=complexAliasArg M p r
  let R:=‖fun j:Fin 4=>(q j).re‖
  have hM:0<M:=by omega
  have hm:0<(M:ℝ):=by exact_mod_cast hM
  have hRp:‖fun j:Fin 4=>(p j).re‖≤Real.pi:=(pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun i=>by simpa [Real.norm_eq_abs] using hp i)
  have hreal:∀ j,|(q j).re|≤Real.pi:=by
    intro j
    rw [show (q j).re=aliasArg M (fun l=>(p l).re) r j from complexAliasArg_re M hM p r j]
    exact centeredAliases_arg k (fun l=>(p l).re) hp r hrA j
  have hRad:r0/(M:ℝ)≤R:=by
    by_cases hz:r=0
    · subst r
      change r0/(M:ℝ)≤‖fun j:Fin 4=>(q0 k p j).re‖
      rw [q0_re_norm]
      exact div_le_div_of_nonneg_right hR hm.le
    · have hh:=aliasArg_norm_nonprincipal M hM (fun l=>(p l).re) hp r hz
      have hEq:(fun j:Fin 4=>(q j).re)=aliasArg M (fun l=>(p l).re) r:=funext (complexAliasArg_re M hM p r)
      rw [show R=‖aliasArg M (fun l=>(p l).re) r‖ by rw [←hEq]]
      exact (div_le_div_of_nonneg_right (hR.trans hRp) hm.le).trans hh
  have hR0:0<R:=(div_pos hr hm).trans_le hRad
  have hcone:∀ j,|(q j).im|≤coneWidth*R:=by
    intro j
    rw [show (q j).im=(p j).im/(M:ℝ) from complexAliasArg_im M hM p r j,abs_div,abs_of_pos hm]
    calc
      _≤coneWidth*r0/(M:ℝ):=div_le_div_of_nonneg_right (him j) hm.le
      _≤_:=by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hRad coneWidth_pos.le
  have hRpi:R≤Real.pi:=(pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun j=>by simpa [Real.norm_eq_abs] using hreal j)
  refine ⟨fun j=>(hcone j).trans ((cone_im_bound R hRpi).trans (by linarith [uniformWidth_positive])),?_⟩
  have hd:=denom_real_cone q hreal hR0 hcone
  exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by positivity:0<(R/Real.pi)^2) hd))

/-- Complete raw graph holomorphic away from the only coarse soft point,
in every centered coordinate chart. -/
theorem fullGraph_centered_diff (k:ℕ) (p:Fin 4→ℂ) (r:ℝ) (hr:0<r)
    (hR:r≤‖fun j:Fin 4=>(p j).re‖)
    (hp:∀ i,|(p i).re|≤Real.pi)
    (him:∀ i,|(p i).im|≤coneWidth*r) (i j:Fin 4):
    DifferentiableAt ℂ (fun w=>fullGraph k (Function.update p j w) i) (p j):=by
  apply fullGraph_slice_diff
  · intro a ha l
    rw [Function.update_eq_self]
    exact (all_alias_cone k p r hr hR hp him a ha).1 l
  · intro a ha
    rw [Function.update_eq_self]
    exact (all_alias_cone k p r hr hR hp him a ha).2

theorem fullGraph_vector_shift (k:ℕ) (p:Fin 4→ℂ) (n:Fin 4→ℤ) (i:Fin 4):
    fullGraph k (fun j=>p j+(n j:ℂ)*(2*(Real.pi:ℂ))) i=fullGraph k p i:=by
  let q(m:ℕ):Fin 4→ℂ:=fun j=>if j.val < m then p j+(n j:ℂ)*(2*(Real.pi:ℂ)) else p j
  have hstep(j:Fin 4):Function.update (q j.val) j (q j.val j+(n j:ℂ)*(2*(Real.pi:ℂ)))=q (j.val+1):=by
    funext l
    by_cases hl:l=j
    · subst l; simp [q]
    · rw [Function.update_of_ne hl]
      unfold q
      have he:l.val<j.val ↔ l.val<j.val+1:=by
        have hn:l.val≠j.val:=fun h=>hl (Fin.ext h)
        omega
      simp [he]
  have h(m:ℕ) (hm:m≤4):fullGraph k (q m) i=fullGraph k p i:=by
    induction m with
    | zero=>simp [q]
    | succ m ih=>
      let j:Fin 4:=⟨m,by omega⟩
      have hh:=fullGraph_int_shift k i j (q m) (n j)
      rw [show Function.update (q m) j (q m j+(n j:ℂ)*(2*(Real.pi:ℂ)))=q (m+1) from hstep j] at hh
      exact hh.trans (ih (by omega))
  have hq:q 4=(fun j=>p j+(n j:ℂ)*(2*(Real.pi:ℂ))):=by funext j; simp [q,j.isLt]
  rw [←hq]
  exact h 4 le_rfl

theorem fullGraph_slice_center_reduce (k:ℕ) (p:Fin 4→ℂ) (i j:Fin 4) (z:ℂ)
    (h: DifferentiableAt ℂ (fun w=>fullGraph k
      (Function.update (fun l=>centerComplex (p l)) j w) i) (centerComplex z)):
    DifferentiableAt ℂ (fun w=>fullGraph k (Function.update p j w) i) z:=by
  let n(l:Fin 4):ℤ:=-centerIndex ((Function.update p j z) l).re
  let f(w:ℂ):ℂ:=w+(n j:ℂ)*(2*(Real.pi:ℂ))
  have hf:Differentiable ℂ f:=differentiable_id.add (differentiable_const _)
  have hz:f z=centerComplex z:=by
    simp [f,n,centerComplex,sub_eq_add_neg,neg_mul]
  rw [←hz] at h
  have hh:=h.comp z (hf z)
  have he(w:ℂ):Function.update (fun l=>centerComplex (p l)) j (f w)=
      fun l=>Function.update p j w l+(n l:ℂ)*(2*(Real.pi:ℂ)):=by
    funext l
    by_cases hl:l=j
    · subst l; simp [f]
    · simp [Function.update_of_ne hl,n,centerComplex,sub_eq_add_neg,neg_mul]
  simpa only [Function.comp_def,he,fullGraph_vector_shift] using hh

theorem fullGraph_real (k:ℕ) (p:Fin 4→ℝ) (hp:∀ i,|p i|≤Real.pi) (i:Fin 4):
    fullGraph k (fun j=>(p j:ℂ)) i=(smoothBandWidth k p i:ℂ):=by
  unfold fullGraph smoothBandWidth XuGap.NativeSmoothBandVector947.smoothGraphVector
  push_cast
  apply Finset.sum_congr rfl
  intro r hr
  rw [←XuGap.NativeSmoothBandNonprincipal947.analyticAliasTerm_eq k p r hr hp i]
  unfold rawTerm XuGap.NativeSmoothBandNonprincipal947.analyticAliasTerm XuGap.NativeSmoothBandPrincipal947.width
  rw [complexAliasArg_real,complexBox_real,complexDenom_real]
  push_cast
  simp [←Complex.ofReal_sin]
  ring

#print axioms XuGap.ActualNativeAwaySlice.fullGraph_split
#print axioms XuGap.ActualNativeAwaySlice.fullGraph_bound
#print axioms XuGap.ActualNativeAwaySlice.all_alias_cone
#print axioms XuGap.ActualNativeAwaySlice.fullGraph_centered_diff
#print axioms XuGap.ActualNativeAwaySlice.fullGraph_vector_shift
#print axioms XuGap.ActualNativeAwaySlice.fullGraph_slice_center_reduce
#print axioms XuGap.ActualNativeAwaySlice.fullGraph_real
end
end XuGap.ActualNativeAwaySlice
