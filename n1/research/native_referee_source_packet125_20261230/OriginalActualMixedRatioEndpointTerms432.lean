import OriginalActualMixedRatioChainWords432
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
/-! Actual held endpoint terms of the original linear residual and
ordered quadratic ratio chain. The endpoint jet is the same held Z
source; every repeated physical endpoint is retained. -/
noncomputable section
open Filter Topology
namespace XuGap.OriginalActualMixedRatioEndpointTerms432
open OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsBudget432
 OriginalActualMixedPhysicalRowsFixedOrder432 OriginalActualMixedRatioChainWords432
variable {M G:Type*}

def pathLast : RatioPath G→G
| .terminal _ y=>y
| .step _ rest=>pathLast rest

def linearRatioMixed (j z:List M→G→ℝ)(i:G)(l:List M):ℝ:=
  splitSum (fun u v=>j u i*z v i) (splitMarks l)

def rightEndpointMixed (E A:List M→G→G→ℝ)(z:List M→G→ℝ)(p:RatioPath G)(l:List M):ℝ:=
  splitSum (fun u v=>chainCoeff E A p u*z v (pathLast p)) (splitMarks l)

def quadraticRatioMixed (E A:List M→G→G→ℝ)(z:List M→G→ℝ)(p:RatioPath G)(l:List M):ℝ:=
  splitSum (fun u v=>z u p.root*rightEndpointMixed E A z p v) (splitMarks l)

theorem linearRatioMixed_curve (j z:List M→ℝ→G→ℝ)(a:M)(s:ℝ)(i:G)(l:List M)
    (hj:∀p,HasDerivAt (fun t=>j p t i) (j (a::p) s i) s)
    (hz:∀p,HasDerivAt (fun t=>z p t i) (z (a::p) s i) s):
    HasDerivAt (fun t=>linearRatioMixed (fun p=>j p t) (fun p=>z p t) i l)
      (linearRatioMixed (fun p=>j p s) (fun p=>z p s) i (a::l)) s:=by
  simp only [linearRatioMixed,splitMarks,splitSum_cons_mark]
  exact splitSum_curve (fun p t=>j p t i) (fun p t=>z p t i) a s (splitMarks l)
    (fun uv _=>hj uv.1) (fun uv _=>hz uv.2)

theorem quadraticRatioMixed_curve (E A:List M→ℝ→G→G→ℝ)(z:List M→ℝ→G→ℝ)(p:RatioPath G)(a:M)(s:ℝ)(l:List M)
    (hE:∀l x y,HasDerivAt (fun t=>E l t x y) (E (a::l) s x y) s)
    (hA:∀l x y,HasDerivAt (fun t=>A l t x y) (A (a::l) s x y) s)
    (hz:∀l i,HasDerivAt (fun t=>z l t i) (z (a::l) s i) s):
    HasDerivAt (fun t=>quadraticRatioMixed (fun k=>E k t) (fun k=>A k t) (fun k=>z k t) p l)
      (quadraticRatioMixed (fun k=>E k s) (fun k=>A k s) (fun k=>z k s) p (a::l)) s:=by
  have hr (q:List M):
      HasDerivAt (fun t=>rightEndpointMixed (fun k=>E k t) (fun k=>A k t) (fun k=>z k t) p q)
        (rightEndpointMixed (fun k=>E k s) (fun k=>A k s) (fun k=>z k s) p (a::q)) s:=by
    simp only [rightEndpointMixed,splitMarks,splitSum_cons_mark]
    exact splitSum_curve (fun u t=>chainCoeff (fun k=>E k t) (fun k=>A k t) p u)
      (fun v t=>z v t (pathLast p)) a s (splitMarks q)
      (fun uv _=>actual_chainCoeff_curve E A a s p uv.1 hE hA) (fun uv _=>hz uv.2 (pathLast p))
  simp only [quadraticRatioMixed,splitMarks,splitSum_cons_mark]
  exact splitSum_curve (fun u t=>z u t p.root)
    (fun v t=>rightEndpointMixed (fun k=>E k t) (fun k=>A k t) (fun k=>z k t) p v) a s (splitMarks l)
    (fun uv _=>hz uv.1 p.root) (fun uv _=>hr uv.2)

theorem actual_linearRatioMixed_price (j z:List M→G→ℝ)(i:G)(l:List M)(b B P:ℝ)
    (hb:0≤b)(hB:0≤B)(hP:1≤P)
    (hj:∀p,p.length≤l.length→|j p i|≤b)
    (hz:∀p,p.length≤l.length→|z p i|≤B*Real.sqrt P):
    |linearRatioMixed j z i l|≤(2:ℝ)^l.length*b*B*P:=by
  have hP0:0≤P:=by linarith
  have hs:Real.sqrt P≤P:=by
    calc
      _≤Real.sqrt (P*P):=Real.sqrt_le_sqrt (le_mul_of_one_le_right hP0 hP)
      _=P:=Real.sqrt_mul_self hP0
  unfold linearRatioMixed
  calc
    _≤splitSum (fun u v=>|j u i*z v i|) (splitMarks l):=splitSum_abs _ _
    _≤splitSum (fun _ _=>b*B*P) (splitMarks l):=by
      apply splitSum_mono
      intro uv huv
      have hlen:uv.1.length+uv.2.length=l.length:=by simpa using (splitMarks_order l uv huv).length_eq
      rw [abs_mul]
      calc
        _≤b*(B*Real.sqrt P):=mul_le_mul (hj uv.1 (by omega)) (hz uv.2 (by omega)) (abs_nonneg _) hb
        _≤b*B*P:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left hs (mul_nonneg hb hB)
    _=_:=by rw [splitSum_const];ring

theorem actual_quadraticRatioMixed_price (E A:List M→G→G→ℝ)(z:List M→G→ℝ)(p:RatioPath G)
    (l:List M)(b B P:ℝ)(hb:0≤b)(hB:0≤B)(hP:0≤P)
    (hC:∀u,u.length≤l.length→|chainCoeff E A p u|≤b)
    (hz1:∀u,u.length≤l.length→|z u p.root|≤B*Real.sqrt P)
    (hz2:∀u,u.length≤l.length→|z u (pathLast p)|≤B*Real.sqrt P):
    |quadraticRatioMixed E A z p l|≤(2:ℝ)^l.length*((2:ℝ)^l.length*b*B^2*P):=by
  have hbs:0≤B*Real.sqrt P:=by positivity
  have hright (q:List M)(hq:q.length≤l.length):
      |rightEndpointMixed E A z p q|≤(2:ℝ)^l.length*(b*(B*Real.sqrt P)):=by
    unfold rightEndpointMixed
    calc
      _≤splitSum (fun u v=>|chainCoeff E A p u*z v (pathLast p)|) (splitMarks q):=splitSum_abs _ _
      _≤splitSum (fun _ _=>b*(B*Real.sqrt P)) (splitMarks q):=by
        apply splitSum_mono
        intro uv huv
        have hlen:uv.1.length+uv.2.length=q.length:=by simpa using (splitMarks_order q uv huv).length_eq
        rw [abs_mul]
        exact mul_le_mul (hC uv.1 (by omega)) (hz2 uv.2 (by omega)) (abs_nonneg _) hb
      _=(2:ℝ)^q.length*(b*(B*Real.sqrt P)):=splitSum_const q _
      _≤_:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq) (mul_nonneg hb hbs)
  unfold quadraticRatioMixed
  calc
    _≤splitSum (fun u v=>|z u p.root*rightEndpointMixed E A z p v|) (splitMarks l):=splitSum_abs _ _
    _≤splitSum (fun _ _=>(2:ℝ)^l.length*b*B^2*P) (splitMarks l):=by
      apply splitSum_mono
      intro uv huv
      have hlen:uv.1.length+uv.2.length=l.length:=by simpa using (splitMarks_order l uv huv).length_eq
      rw [abs_mul]
      calc
        _≤(B*Real.sqrt P)*((2:ℝ)^l.length*(b*(B*Real.sqrt P))):=mul_le_mul
          (hz1 uv.1 (by omega)) (hright uv.2 (by omega)) (abs_nonneg _) hbs
        _=_:=by
          rw [show (B*Real.sqrt P)*((2:ℝ)^l.length*(b*(B*Real.sqrt P)))=
            (2:ℝ)^l.length*b*B^2*(Real.sqrt P)^2 by ring,Real.sq_sqrt hP]
    _=_:=splitSum_const l _

end XuGap.OriginalActualMixedRatioEndpointTerms432
#print axioms XuGap.OriginalActualMixedRatioEndpointTerms432.linearRatioMixed_curve
#print axioms XuGap.OriginalActualMixedRatioEndpointTerms432.quadraticRatioMixed_curve
#print axioms XuGap.OriginalActualMixedRatioEndpointTerms432.actual_linearRatioMixed_price
#print axioms XuGap.OriginalActualMixedRatioEndpointTerms432.actual_quadraticRatioMixed_price
