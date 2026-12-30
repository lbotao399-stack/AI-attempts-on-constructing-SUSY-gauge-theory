import OriginalActualMixedWindowInterior432
import OriginalActualMixedExteriorOutside432
import OriginalActualPhysicalWindowExponentialBind432
import OriginalActualInverseMixedExpBudget432
import Mathlib.Tactic
/-! All-order exterior actual selected defect (10.22); uI removed
strictly before abs, one physical margin, a fixed demanded derivative
order and no introduced independent rare array. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedExteriorExp432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsBudget432
 OriginalActualMixedPhysicalRowsFixedOrder432 OriginalActualMixedWindowExterior432 OriginalActualMixedWindowInterior432
 OriginalActualMixedExteriorOutside432 OriginalActualInverseWordWeighted432
variable {M X:Type*} {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]

def inverseCap (B t u:ℝ)(q:List M):ℝ:=if q=[] then B/(1+u) else B*t/(1+u)^2

omit [Fintype G] [DecidableEq G] [Fintype R] in
theorem inverseCap_nonneg (B t u:ℝ)(hB:0≤B)(ht:0≤t)(hu:0≤u)(q:List M):
    0 ≤ inverseCap B t u q:=by unfold inverseCap;split <;> positivity

omit [Fintype G] [DecidableEq G] [Fintype R] in
theorem mixed_outer_scalar (B K t u:ℝ)(hB:0≤B)(hK:0≤K)(ht:0≤t)(ht1:t≤1)(hu:0≤u)
    (p q l:List M)(hp:(p++q).Perm l):
    physicalCap K t p*inverseCap B t u q≤K*B/(1+u)*(if l=[] then 1 else t):=by
  have h1:0<1+u:=by linarith
  by_cases hl:l=[]
  · have hh:=hp.length_eq
    simp [hl] at hh
    rcases hh with ⟨hpn,hqn⟩
    have he:p=[]:=hpn
    have hf:q=[]:=hqn
    simp [physicalCap,inverseCap,hl,he,hf]
    ring_nf
    exact le_rfl
  · by_cases hq:q=[]
    · have hpn:p≠[]:=fun he=>hl (by simpa [he,hq] using hp.symm)
      simp [physicalCap,inverseCap,hpn,hq,hl]
      ring_nf
      exact le_rfl
    · have hprice:inverseCap B t u q≤B*t/(1+u):=by
        rw [inverseCap,if_neg hq]
        exact div_le_div_of_nonneg_left (mul_nonneg hB ht) h1 (by nlinarith [mul_nonneg hu hu])
      calc
        _≤K*(B*t/(1+u)):=mul_le_mul (physicalCap_le K t hK ht1 p) hprice
          (inverseCap_nonneg B t u hB ht hu q) hK
        _=_:=by simp [hl];ring

theorem actual_mixed_exterior_exp (w:Windows I G)(F:List M→X→Rows G R)
    (O:NativeWindowRoster G)(u:ℝ)(hu:0≤u)(S:Set X)(curve:M→X→ℝ→X)
    (hzero:∀a x,curve a x 0=x)(hstay:∀a x,x∈S→∀ᶠs in 𝓝 0,curve a x s∈S)
    (hpos:∀x∈S,(fullSelectedGram w (F [] x)).PosDef)
    (hL:∀a p x,x∈S→∀r j,HasDerivAt (fun t=>(F p (curve a x t)).L r j)
      ((F (a::p) x).L r j) 0)
    (x:X)(hx:x∈S)(l:List M)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ T B K t Shell margin:ℝ)
    (hρ:0≤ρ)(hT:1≤T)(hB:0≤B)(hK:0≤K)(ht:0≤t)(ht1:t≤1)(hShell0:0≤Shell)
    (hd:∀j k,0≤d j k)(hτ:∀j,0≤τ j)(htri:∀j k i,d j i≤d j k+d k i)
    (hmove:∀j k,τ k≤τ j*T*Real.exp ((2*ρ)*d j k))
    (hShell:∀j,∑k:G,Real.exp (-(2*ρ)*d j k)≤Shell)
    (hmargin:∀i j,j∉O.patch i→margin≤d j i)
    (hA:∀p,p.length≤l.length→∀j k,|mixedGram w (fun p=>F p x) p j k|≤
      physicalCap K t p*τ j^p.length*Real.exp (-((l.length:ℝ)+2)*(2*ρ)*d j k))
    (hR:∀q,q.length≤l.length→∀j i,|mixedWindowColumn w (fun p=>F p x) O u q j i|≤
      inverseCap B t u q*τ j^q.length*Real.exp (-(2*ρ)*d j i))
    (j i:G):
    |mixedExteriorDefect w (fun p=>F p x) O u l j i|≤
      (2:ℝ)^l.length*(K*B/(1+u)*(if l=[] then 1 else t)*T^l.length*Shell)*
      τ j^l.length*Real.exp (-ρ*margin-ρ*d j i):=by
  let F0:=fun p=>F p x
  have htau:=hτ j
  have ht' :0≤(if l=[] then (1:ℝ) else t):=by split <;> positivity
  have hU :0<1+u:=by linarith
  let C:=K*B/(1+u)*(if l=[] then 1 else t)*T^l.length*Shell*
    τ j^l.length*Real.exp (-ρ*margin-ρ*d j i)
  have hC:0≤C:=by dsimp [C];positivity
  by_cases hj:j∈O.patch i
  · rw [actual_mixed_interior_zero w F O u hu S curve hzero hstay hpos hL l i j hj x hx,abs_zero]
    positivity
  · rw [actual_mixedExterior_outside_products w F0 O u l i j hj]
    have hp (p:List M×List M)(hp:p∈splitMarks l):
        |(mixedGram w F0 p.1*mixedWindowColumn w F0 O u p.2) j i|≤C:=by
      have horder:=splitMarks_order l p hp
      have hlen:p.1.length+p.2.length=l.length:=by simpa using horder.length_eq
      have hp1:p.1.length≤l.length:=by omega
      have hp2:p.2.length≤l.length:=by omega
      have hm:=actual_root_matrix_product (mixedGram w F0 p.1) (mixedWindowColumn w F0 O u p.2) d τ
        (2*ρ) (physicalCap K t p.1) (inverseCap B t u p.2) T Shell p.1.length p.2.length l.length hp2
        (by positivity) (physicalCap_nonneg K t hK ht _) (inverseCap_nonneg B t u hB ht hu _) (by linarith)
        hτ hd hmove htri (hA p.1 hp1) (hR p.2 hp2) hShell j i
      rw [hlen] at hm
      apply hm.trans
      have hs:=mixed_outer_scalar B K t u hB hK ht ht1 hu p.1 p.2 l horder
      have hTpow:T^p.2.length≤T^l.length:=pow_le_pow_right₀ hT hp2
      have hpair:physicalCap K t p.1*inverseCap B t u p.2*T^p.2.length≤
          K*B/(1+u)*(if l=[] then 1 else t)*T^l.length:=
        mul_le_mul hs hTpow (pow_nonneg (by linarith) _) (by positivity)
      have he:Real.exp (-(2*ρ)*d j i)≤Real.exp (-ρ*margin-ρ*d j i):=by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (hmargin i j hj) hρ]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpair hShell0) (pow_nonneg htau _))
        he (Real.exp_nonneg _) (by positivity)
    calc
      _≤splitSum (fun p q=>|(mixedGram w F0 p*mixedWindowColumn w F0 O u q) j i|) (splitMarks l):=splitSum_abs _ _
      _≤splitSum (fun _ _=>C) (splitMarks l):=splitSum_mono _ _ _ hp
      _=_:=by rw [splitSum_const];dsimp [C];ring

end XuGap.OriginalActualMixedExteriorExp432
#print axioms XuGap.OriginalActualMixedExteriorExp432.inverseCap_nonneg
#print axioms XuGap.OriginalActualMixedExteriorExp432.mixed_outer_scalar
#print axioms XuGap.OriginalActualMixedExteriorExp432.actual_mixed_exterior_exp
