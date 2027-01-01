import B7ActualOldVacuumWindingBackwardRecurrence432
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact original n_s and b(x_s) geometric source for winding
Lemma1(3), true stage-local bounds no short zero in P. -/
noncomputable section
namespace B7ActualOldWinding

theorem nu_growth (L n n' b b':ℝ)(hL:0≤L)(hn:0≤n)(hb:0<b)(hb':0<b')
    (hn':n'=L*n)(hbb:b'≤2*b):
    (L/2)*(n/b)≤n'/b':=by
  rw [hn']
  have hh:0<2*b:=by positivity
  have h:=div_le_div_of_nonneg_left (mul_nonneg hL hn) hb' hbb
  calc
    _=L*n/(2*b):=by ring
    _≤_:=h

theorem actual_schedule_winding (N:ℕ)(n b e:ℕ→ℝ)(L A C B c:ℝ)
    (hL:3≤L)(hn:∀s,0<n s)(hb:∀s,0<b s)
    (hN:∀s,n (s+1)=L*n s)(hBsam:∀s,b (s+1)≤2*b s)
    (hA:1≤A)(hC:0≤C)(hB:0≤B)(hc:0<c)(hCB:2*C≤B)
    (hDelay:Real.log (2*A)/(c*(L/2-1))≤n 0/b 0)
    (hTop:e N≤B*Real.exp (-c*(n N/b N)))
    (hStep:∀s<N,e s≤A*e (s+1)+C*Real.exp (-(2*c)*(n s/b s))):
    ∀s≤N,e s≤B*Real.exp (-c*(n s/b s)):=by
  let ν:ℕ→ℝ:=fun s=>n s/b s
  have hν:∀s,0≤ν s:=fun s=>div_nonneg (hn s).le (hb s).le
  have hGrow:∀s,(L/2)*ν s≤ν (s+1):=fun s=>
    nu_growth L _ _ _ _ (by linarith) (hn s).le (hb s) (hb (s+1)) (hN s) (hBsam s)
  have hMono:∀s,ν 0≤ν s:=by
    intro s
    induction s with
    | zero=>rfl
    | succ s ih=>exact ih.trans ((le_mul_of_one_le_left (hν s) (by linarith)).trans (hGrow s))
  have hDelay':∀s,Real.log (2*A)≤c*(L/2-1)*ν s:=by
    intro s
    have hh := (div_le_iff₀ (mul_pos hc (by linarith : 0<L/2-1))).mp (hDelay.trans (hMono s))
    linarith
  have hsmall:∀s,A*Real.exp (-c*(L/2-1)*ν s)≤1/2:=by
    intro s
    have h:=Real.exp_le_exp.mpr (neg_le_neg (hDelay' s))
    rw [Real.exp_neg (Real.log (2*A)),Real.exp_log (show 0<2*A by linarith)] at h
    calc
      A*Real.exp (-c*(L/2-1)*ν s)=A*Real.exp (-(c*(L/2-1)*ν s)):=by ring
      _≤A*(2*A)⁻¹:=mul_le_mul_of_nonneg_left h (by linarith)
      _=1/2:=by field_simp
  exact actual_backward_winding N ν e A C B c (L/2) hν hGrow (by linarith)
     hC hB hc (by linarith) hsmall hCB hTop hStep

end B7ActualOldWinding
