import OriginalActualSelectedResolventSplit851
import OriginalActualPrincipalWeightedDefect851
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Optimize the SAME signed resolvent split at a physical distance.
All coefficients depend only on original uniform m,M,B,ρ, never on
the selected period, width, window, or shifted u. -/
namespace XuGap.ActualResolventExponential851
open Matrix ActualSelectedResolventSplit851 ActualPrincipalWeightedDefect851
 ActualPrincipalPathPower851 ActualPrincipalGramSpectral851
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section

def splitAlpha (ρ B:ℝ):ℝ:=ρ/(4*(1+Real.log B))
def splitRate (ρ B q:ℝ):ℝ:=min (ρ/2) (-splitAlpha ρ B*Real.log q)
def splitConstant (ρ B q:ℝ):ℝ:=B*(1+4*splitAlpha ρ B/ρ)+(1-q)⁻¹

theorem actualOptimizedSplit (ρ B q d:ℝ)(hρ:0<ρ)(hB:1≤B)(hq:0<q)(hql:q<1)(hd:0≤d):
    ∃ n:ℕ, (n:ℝ)*B^n*Real.exp (-ρ*d)+q^n/(1-q)≤
      splitConstant ρ B q*Real.exp (-splitRate ρ B q*d):=by
  let α:=splitAlpha ρ B
  let σ:=splitRate ρ B q
  have hBp:0<B:=by linarith
  have hlog:0≤Real.log B:=Real.log_nonneg hB
  have hlogq:Real.log q<0:=Real.log_neg hq hql
  have hpos:0<4*(1+Real.log B):=by linarith
  have hα:0<α:=div_pos hρ hpos
  have he:α*(1+Real.log B)=ρ/4:=by
    dsimp [α,splitAlpha]
    field_simp
  have hαB:α*Real.log B≤ρ/4:=by nlinarith
  let n:=⌈α*d⌉₊
  have hn0:α*d≤(n:ℝ):=Nat.le_ceil _
  have hn1:(n:ℝ)≤α*d+1:=(Nat.ceil_lt_add_one (mul_nonneg hα.le hd)).le
  have hσ1:σ≤ρ/2:=min_le_left _ _
  have hσ2:σ≤ -α*Real.log q:=min_le_right _ _
  have hBpow:B^n≤B*Real.exp (ρ*d/4):=by
    calc
      _=Real.exp ((n:ℝ)*Real.log B):=by rw [Real.exp_nat_mul,Real.exp_log hBp]
      _≤Real.exp (Real.log B+ρ*d/4):=by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hn1 hlog,mul_le_mul_of_nonneg_right hαB hd]
      _=_:=by rw [Real.exp_add,Real.exp_log hBp]
  have hy:0≤ρ*d/4:=by positivity
  have hy1:1≤Real.exp (ρ*d/4):=Real.one_le_exp hy
  have hyy:ρ*d/4≤Real.exp (ρ*d/4):=by linarith [Real.add_one_le_exp (ρ*d/4)]
  have hratio:0≤4*α/ρ:=by positivity
  have hey:(4*α/ρ)*(ρ*d/4)=α*d:=by field_simp
  have hαd:α*d≤(4*α/ρ)*Real.exp (ρ*d/4):=by rw [←hey]; exact mul_le_mul_of_nonneg_left hyy hratio
  have hnpoly:(n:ℝ)≤(1+4*α/ρ)*Real.exp (ρ*d/4):=by nlinarith only [hn1,hαd,hy1]
  have hfirst:(n:ℝ)*B^n*Real.exp (-ρ*d)≤B*(1+4*α/ρ)*Real.exp (-σ*d):=by
    calc
      _≤((1+4*α/ρ)*Real.exp (ρ*d/4))*(B*Real.exp (ρ*d/4))*Real.exp (-ρ*d):=
        mul_le_mul_of_nonneg_right (mul_le_mul hnpoly hBpow (by positivity) (by positivity)) (Real.exp_nonneg _)
      _=B*(1+4*α/ρ)*Real.exp (-(ρ/2)*d):=by
        rw [show ((1+4*α/ρ)*Real.exp (ρ*d/4))*(B*Real.exp (ρ*d/4))*Real.exp (-ρ*d)=
          B*(1+4*α/ρ)*(Real.exp (ρ*d/4)*Real.exp (ρ*d/4)*Real.exp (-ρ*d)) by ring]
        rw [←Real.exp_add,←Real.exp_add]
        congr 2
        ring
      _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hσ1 hd])) (by positivity)
  have hqpow:q^n≤Real.exp (-σ*d):=by
    rw [←Real.exp_log hq,←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonpos_right hn0 hlogq.le,mul_le_mul_of_nonneg_right hσ2 hd]
  have hsecond:q^n/(1-q)≤(1-q)⁻¹*Real.exp (-σ*d):=by
    rw [div_eq_mul_inv,mul_comm (1-q)⁻¹]
    exact mul_le_mul_of_nonneg_right hqpow (by positivity)
  refine ⟨n,?_⟩
  dsimp [splitConstant,σ,α] at hfirst hsecond ⊢
  nlinarith only [hfirst,hsecond]

theorem actualSplitRatePositive (ρ B q:ℝ)(hρ:0<ρ)(hB:1≤B)(hq:0<q)(hql:q<1):
    0<splitRate ρ B q:=by
  have hlog:0≤Real.log B:=Real.log_nonneg hB
  have hα:0<splitAlpha ρ B:=div_pos hρ (by linarith)
  have hq':Real.log q<0:=Real.log_neg hq hql
  unfold splitRate
  exact lt_min (by linarith) (mul_pos_of_neg_of_neg (neg_neg_of_pos hα) hq')

variable {I:Type}[Fintype I][DecidableEq I][Nonempty I]

theorem actualResolventUniformExp (A:Matrix I I ℝ)(m M u:ℝ)(hm:0<m)(hM:m<M)(hu:0≤u)
    (hL:(A-m•(1:Matrix I I ℝ)).PosSemidef)(hU:(M•(1:Matrix I I ℝ)-A).PosSemidef)
    (d:I→I→ℝ)(ρ B:ℝ)(hρ:0<ρ)(hB:0≤B)
    (hzero:∀ i,d i i=0)(hd:∀ i j,0≤d i j)(htri:∀ i j k,d i j≤d i k+d k j)
    (hrow:∀ i,∑ j:I,weightAbs d ρ A i j≤B)(i j:I):
    let q:=(M-m)/M
    let W:=1+B/M
    |((A+u•(1:Matrix I I ℝ))⁻¹) i j|≤
      (M+u)⁻¹*splitConstant ρ W q*Real.exp (-splitRate ρ W q*d i j):=by
  let q:=(M-m)/M
  let W:=1+B/M
  have hMp:0<M:=hm.trans hM
  have hW:1≤W:=by dsimp [W]; linarith [div_nonneg hB hMp.le]
  have hq:0<q:=div_pos (by linarith) hMp
  have hql:q<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  obtain ⟨n,hn⟩:=actualOptimizedSplit ρ W q (d i j) hρ hW hq hql (hd i j)
  have hT:=actualWeightedDefectRow A d ρ B M u hzero hB hMp hu hrow
  have he:=actualResolventCutoffEntry A m M u hm hM hu hL hU d ρ W hρ.le hW hzero htri hT n i j
  calc
    _≤_:=he
    _≤(M+u)⁻¹*(splitConstant ρ W q*Real.exp (-splitRate ρ W q*d i j)):=
      mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (by linarith))
    _=_:=by ring

end
end XuGap.ActualResolventExponential851
#print axioms XuGap.ActualResolventExponential851.actualOptimizedSplit
#print axioms XuGap.ActualResolventExponential851.actualSplitRatePositive
#print axioms XuGap.ActualResolventExponential851.actualResolventUniformExp
