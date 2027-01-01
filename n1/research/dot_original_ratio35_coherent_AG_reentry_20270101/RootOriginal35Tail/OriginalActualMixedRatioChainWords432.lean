import OriginalActualMixedPhysicalRowsFixedOrder432
import Mathlib.Tactic
/-! Actual ordered ratio coefficient chain BEFORE summing physical
intermediate indices. Every E occurrence keeps its own rare price;
all derivative allocations preserve ordered marks and repeated positions.
The native half-weight shell sum can now consume this same per-label bound. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedRatioChainWords432
open OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsBudget432
 OriginalActualMixedPhysicalRowsFixedOrder432
variable {M G:Type*}

inductive RatioPath (G:Type*)
| terminal (x y:G)
| step (x:G)(rest:RatioPath G)

def RatioPath.root : RatioPath G→G
| .terminal x _=>x
| .step x _=>x

def RatioPath.errors : RatioPath G→ℕ
| .terminal _ _=>0
| .step _ rest=>rest.errors+1

def RatioPath.distance (d:G→G→ℝ):RatioPath G→ℝ
| .terminal x y=>d x y
| .step x rest=>d x rest.root+rest.distance d

def chainCoeff (E A:List M→G→G→ℝ):RatioPath G→List M→ℝ
| .terminal x y,l=>A l x y
| .step x rest,l=>splitSum (fun u v=>E u x rest.root*chainCoeff E A rest v) (splitMarks l)

theorem actual_chainCoeff_curve (E A:List M→ℝ→G→G→ℝ)(a:M)(s:ℝ)(p:RatioPath G)(l:List M)
    (hE:∀l x y,HasDerivAt (fun t=>E l t x y) (E (a::l) s x y) s)
    (hA:∀l x y,HasDerivAt (fun t=>A l t x y) (A (a::l) s x y) s):
    HasDerivAt (fun t=>chainCoeff (fun k=>E k t) (fun k=>A k t) p l)
      (chainCoeff (fun k=>E k s) (fun k=>A k s) p (a::l)) s:=by
  induction p generalizing l with
  | terminal x y=>exact hA l x y
  | step x rest ih=>
    simp only [chainCoeff,splitMarks,splitSum_cons_mark]
    exact splitSum_curve (fun u t=>E u t x rest.root)
      (fun v t=>chainCoeff (fun k=>E k t) (fun k=>A k t) rest v) a s
      (splitMarks l) (fun uv _=>hE uv.1 x rest.root) (fun uv _=>ih uv.2)

theorem actual_chainCoeff_per_label_price (E A:List M→G→G→ℝ)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ T E0 A0:ℝ)(k:ℕ)(p:RatioPath G)(l:List M)(hl:l.length≤k)
    (hρ:0≤ρ)(hT:1≤T)(hE0:0≤E0)(hA0:0≤A0)(hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (hE:∀l,l.length≤k→∀x y,|E l x y|≤E0*τ x^l.length*Real.exp (-((k:ℝ)+1)*ρ*d x y))
    (hA:∀l,l.length≤k→∀x y,|A l x y|≤A0*τ x^l.length*Real.exp (-ρ*d x y)):
    |chainCoeff E A p l|≤A0*((2:ℝ)^k*E0*T^k)^p.errors*τ p.root^l.length*Real.exp (-ρ*p.distance d):=by
  let K:=(2:ℝ)^k*E0*T^k
  have hT0:0≤T:=by linarith
  have hK:0≤K:=by dsimp [K];positivity
  induction p generalizing l with
  | terminal x y=>simpa [chainCoeff,RatioPath.root,RatioPath.errors,RatioPath.distance] using hA l hl x y
  | step x rest ih=>
    let y:=rest.root
    let D:=A0*K^rest.errors*E0*T^k*τ x^l.length*Real.exp (-ρ*(d x y+rest.distance d))
    have htx:=hτ x
    have hD:0≤D:=by dsimp [D];positivity
    have hterm (uv:List M×List M)(huv:uv∈splitMarks l):
        |E uv.1 x y*chainCoeff E A rest uv.2|≤D:=by
      have hlen:uv.1.length+uv.2.length=l.length:=by simpa using (splitMarks_order l uv huv).length_eq
      have hu:uv.1.length≤k:=by omega
      have hv:uv.2.length≤k:=by omega
      have hty:=hτ y
      have hpw:τ y^uv.2.length≤τ x^uv.2.length*T^uv.2.length*Real.exp ((uv.2.length:ℝ)*ρ*d x y):=by
        have he:Real.exp (ρ*d x y)^uv.2.length=Real.exp ((uv.2.length:ℝ)*ρ*d x y):=by
          rw [←Real.exp_nat_mul,mul_assoc]
        calc
          _≤(τ x*T*Real.exp (ρ*d x y))^uv.2.length:=pow_le_pow_left₀ hty (hmove x y) _
          _=_:=by rw [mul_pow,mul_pow,he]
      have hv':(uv.2.length:ℝ)≤k:=by exact_mod_cast hv
      have he:Real.exp (-((k:ℝ)+1)*ρ*d x y)*Real.exp ((uv.2.length:ℝ)*ρ*d x y)≤Real.exp (-ρ*d x y):=by
        rw [←Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hv') hρ) (hd x y)])
      rw [abs_mul]
      calc
        _≤(E0*τ x^uv.1.length*Real.exp (-((k:ℝ)+1)*ρ*d x y))*
            (A0*K^rest.errors*τ y^uv.2.length*Real.exp (-ρ*rest.distance d)):=by
          exact mul_le_mul (hE uv.1 hu x y) (ih uv.2 hv) (abs_nonneg _) (by positivity)
        _≤(E0*τ x^uv.1.length*Real.exp (-((k:ℝ)+1)*ρ*d x y))*
            (A0*K^rest.errors*(τ x^uv.2.length*T^uv.2.length*Real.exp ((uv.2.length:ℝ)*ρ*d x y))*Real.exp (-ρ*rest.distance d)):=by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw (by positivity)) (Real.exp_nonneg _)
        _=A0*K^rest.errors*E0*T^uv.2.length*τ x^l.length*
           (Real.exp (-((k:ℝ)+1)*ρ*d x y)*Real.exp ((uv.2.length:ℝ)*ρ*d x y))*Real.exp (-ρ*rest.distance d):=by
          rw [←hlen,pow_add];ring
        _≤A0*K^rest.errors*E0*T^k*τ x^l.length*Real.exp (-ρ*d x y)*Real.exp (-ρ*rest.distance d):=by
          have ht:=pow_le_pow_right₀ hT hv
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
              (pow_nonneg htx _)) he (by positivity) (by positivity)) (Real.exp_nonneg _)
        _=D:=by dsimp [D];rw [show -ρ*(d x y+rest.distance d)= -ρ*d x y+(-ρ*rest.distance d) by ring,Real.exp_add];ring
    change |splitSum (fun u v=>E u x y*chainCoeff E A rest v) (splitMarks l)|≤_
    calc
      _≤splitSum (fun u v=>|E u x y*chainCoeff E A rest v|) (splitMarks l):=splitSum_abs _ _
      _≤splitSum (fun _ _=>D) (splitMarks l):=splitSum_mono _ _ _ hterm
      _=(2:ℝ)^l.length*D:=splitSum_const l D
      _≤(2:ℝ)^k*D:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hD
      _=_:=by
        change (2:ℝ)^k*D=A0*K^(rest.errors+1)*τ x^l.length*Real.exp (-ρ*(d x y+rest.distance d))
        rw [pow_succ]
        dsimp only [D,K]
        ring

end XuGap.OriginalActualMixedRatioChainWords432
#print axioms XuGap.OriginalActualMixedRatioChainWords432.actual_chainCoeff_curve
#print axioms XuGap.OriginalActualMixedRatioChainWords432.actual_chainCoeff_per_label_price
