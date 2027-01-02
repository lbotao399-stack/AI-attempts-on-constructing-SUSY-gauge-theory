import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Finite fixed-stage upper bound on the exact canonical real R0
factorization. Algebra only; actual legal sample caps are supplied
from the literal physical selected rows, grouped prior, region,
Wick/post, ratio and original one-Gaussian proof. No independent
probability factor or sharp rooted estimate. Native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem actualPresectorFiniteListProductCapJan02(xs:List ℝ)(C:ℝ)(N:ℕ)
    (hC:1≤C)(hx:∀x∈xs,0≤x∧x≤C)(hN:xs.length≤N):
    xs.prod≤C^N:=by
  have hlocal:∀l:List ℝ,(∀x∈l,0≤x∧x≤C)→l.prod≤C^l.length:=by
    intro l
    induction l with
    | nil=>simp
    | cons x l ih=>
      intro hl
      have hprod:0≤l.prod:=List.prod_nonneg (fun a ha=>(hl a (by simp [ha])).1)
      have h0:=ih (fun a ha=>hl a (by simp [ha]))
      simp only [List.prod_cons,List.length_cons,pow_succ]
      calc
        x*l.prod≤C*l.prod:=mul_le_mul_of_nonneg_right (hl x (by simp)).2 hprod
        _≤C*C^l.length:=mul_le_mul_of_nonneg_left h0 (by linarith)
        _=C^l.length*C:=mul_comm _ _
  exact (hlocal xs hx).trans (pow_le_pow_right₀ hC hN)

theorem actualPresectorRatioModifiedCapJan02(x X Kc:ℝ)
    (hx:0≤x)(hX:x≤X)(h1:1≤X):
    x*Real.exp ((2+8*Kc)*x)≤
      X*Real.exp ((2+8*max 0 Kc)*X):=by
  have hK:Kc≤max 0 Kc:=le_max_right _ _
  have hM:0≤max 0 Kc:=le_max_left _ _
  have he:((2+8*Kc)*x)≤(2+8*max 0 Kc)*X:=by
    calc
      _≤(2+8*max 0 Kc)*x:=mul_le_mul_of_nonneg_right (by linarith) hx
      _≤_:=mul_le_mul_of_nonneg_left hX (by linarith)
  exact mul_le_mul hX (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by linarith)

/-- Same exact real R0 after its original factorization. The
individual V/Sc list caps are from the actual preselected finite
physical population and can be refined to separate products
without changing this crude bound. -/
theorem actualPresectorCanonicalRealR0CapJan02
    (phase phaseCap owner rare:ℝ)
    (v score ratio:List ℝ)
    (V Sc X Kc:ℝ)(nV nSc nQ:ℕ)
    (hPhase:0≤phase∧phase≤phaseCap)
    (hOwner:0≤owner∧owner≤1)(hRare:0≤rare∧rare≤1)
    (hV:1≤V)(hSc:1≤Sc)(hX:1≤X)
    (hv:∀x∈v,0≤x∧x≤V)
    (hsc:∀x∈score,0≤x∧x≤Sc)
    (hq:∀x∈ratio,0≤x∧x≤X)
    (hnV:v.length≤nV)(hnSc:score.length≤nSc)(hnQ:ratio.length≤nQ):
    Real.exp (3/8)*phase*owner*v.prod*score.prod*
      (ratio.map (fun x=>x*Real.exp ((2+8*Kc)*x))).prod*rare≤
      Real.exp (3/8)*phaseCap*V^nV*Sc^nSc*
        (X*Real.exp ((2+8*max 0 Kc)*X))^nQ:=by
  have hv0:0≤v.prod:=List.prod_nonneg (fun x hx=>(hv x hx).1)
  have hs0:0≤score.prod:=List.prod_nonneg (fun x hx=>(hsc x hx).1)
  let qcap:=X*Real.exp ((2+8*max 0 Kc)*X)
  have hqcap:1≤qcap:=by
    have hExp:1≤Real.exp ((2+8*max 0 Kc)*X):=
      Real.one_le_exp_iff.mpr (by positivity)
    have hX0:0≤X:=by linarith
    exact (hX.trans (by simpa using mul_le_mul_of_nonneg_left hExp hX0))
  have hr0:0≤(ratio.map (fun x=>x*Real.exp ((2+8*Kc)*x))).prod:=by
    apply List.prod_nonneg
    intro y hy
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
    exact mul_nonneg (hq x hx).1 (Real.exp_nonneg _)
  have hvb:=actualPresectorFiniteListProductCapJan02 v V nV hV hv hnV
  have hsb:=actualPresectorFiniteListProductCapJan02 score Sc nSc hSc hsc hnSc
  have hrb:(ratio.map (fun x=>x*Real.exp ((2+8*Kc)*x))).prod≤qcap^nQ:=by
    apply actualPresectorFiniteListProductCapJan02 _ qcap nQ hqcap
    · intro y hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      exact ⟨mul_nonneg (hq x hx).1 (Real.exp_nonneg _),
        actualPresectorRatioModifiedCapJan02 x X Kc (hq x hx).1 (hq x hx).2 hX⟩
    · simpa using hnQ
  have hPhase0:0≤phaseCap:=hPhase.1.trans hPhase.2
  have hV0:0≤V:=by linarith
  have hSc0:0≤Sc:=by linarith
  have hq0:0≤qcap:=by linarith
  have h0:=mul_le_mul_of_nonneg_left hPhase.2 (Real.exp_nonneg (3/8))
  have h1:=mul_le_mul h0 hOwner.2 hOwner.1
    (mul_nonneg (Real.exp_nonneg (3/8)) hPhase0)
  have h2:=mul_le_mul h1 hvb hv0
    (by positivity : 0≤Real.exp (3/8)*phaseCap*1)
  have h3:=mul_le_mul h2 hsb hs0
    (by positivity : 0≤Real.exp (3/8)*phaseCap*1*V^nV)
  have h4:=mul_le_mul h3 hrb hr0
    (by positivity : 0≤Real.exp (3/8)*phaseCap*1*V^nV*Sc^nSc)
  have h5:=mul_le_mul h4 hRare.2 hRare.1
    (by positivity : 0≤Real.exp (3/8)*phaseCap*1*V^nV*Sc^nSc*qcap^nQ)
  simpa only [mul_one,qcap] using h5

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPresectorFiniteListProductCapJan02
#print axioms Step17Source.Occupied.Marked.actualPresectorCanonicalRealR0CapJan02
