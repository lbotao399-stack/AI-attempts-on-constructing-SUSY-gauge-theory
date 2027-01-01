import ActualOldOrdinaryWilsonComplexConeVariation432
import ActualHistoryCenteredAliasGeometry432
import Mathlib.Analysis.Real.Pi.Bounds
/-! Actual microscopic Wilson nonprincipal alias cone. Direct
real lower + explicit small-imaginary perturbation, true q_l
geometry, no abstract unspecified strip constant. Uniform
|sin q/(Ω+K)|/L ≤C/(1+|center l_μ|) whenever chosen axis nonprincipal.
Analytic branch continuity is a separate receipt. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1200000

def actualOldOrdinaryWilsonConeC432:ℝ:=1/(18*Real.pi^2)
def actualOldOrdinaryWilsonConeκ432:ℝ:=actualOldOrdinaryWilsonConeC432/808

theorem actualOldOrdinaryWilsonRealL1Square432(x:Fin 4→ℝ):
    (actualOldOrdinaryWilsonL1Real432 x)^2≤4*∑i:Fin 4,(x i)^2:=by
  unfold actualOldOrdinaryWilsonL1Real432
  simp only [Fin.sum_univ_four]
  nlinarith [sq_nonneg (|x 0|-|x 1|),sq_nonneg (|x 0|-|x 2|),sq_nonneg (|x 0|-|x 3|),
    sq_nonneg (|x 1|-|x 2|),sq_nonneg (|x 1|-|x 3|),sq_nonneg (|x 2|-|x 3|),
    sq_abs (x 0),sq_abs (x 1),sq_abs (x 2),sq_abs (x 3)]

theorem actualOldOrdinaryWilsonComplexConeLower432(x y:Fin 4→ℝ)
    (hx:∀i,|x i|≤3*Real.pi/2)(hX:0<actualOldOrdinaryWilsonL1Real432 x)
    (hy:actualOldOrdinaryWilsonL1Real432 y≤1)
    (hcone:actualOldOrdinaryWilsonL1Real432 y≤actualOldOrdinaryWilsonConeκ432*actualOldOrdinaryWilsonL1Real432 x):
    let X:=actualOldOrdinaryWilsonL1Real432 x
    let q:HistMomentum:=fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I
    actualOldOrdinaryWilsonConeC432*X^2/2≤
      ‖actualOldOrdinaryBandOmegaLiteral432 q+actualOldOrdinaryBandKLiteral432 q‖:=by
  dsimp
  let X:=actualOldOrdinaryWilsonL1Real432 x
  let Y:=actualOldOrdinaryWilsonL1Real432 y
  let c:=actualOldOrdinaryWilsonConeC432
  let k:=actualOldOrdinaryWilsonConeκ432
  let q:HistMomentum:=fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I
  let p:HistMomentum:=fun i=>(x i:ℂ)
  let A:=actualOldOrdinaryBandOmegaLiteral432 q+actualOldOrdinaryBandKLiteral432 q
  let B:=actualOldOrdinaryBandOmegaLiteral432 p+actualOldOrdinaryBandKLiteral432 p
  have hc:0<c:=by dsimp [c,actualOldOrdinaryWilsonConeC432];positivity
  have hY:0≤Y:=by dsimp [Y,actualOldOrdinaryWilsonL1Real432];positivity
  have hX24:X≤24:=by
    dsimp [X,actualOldOrdinaryWilsonL1Real432]
    calc
      _≤∑i:Fin 4,3*Real.pi/2:=Finset.sum_le_sum (fun i _=>hx i)
      _≤_:=by simp [nsmul_eq_mul];linarith [Real.pi_lt_four]
  have hκ:0≤k ∧ k≤1:=by
    dsimp [k,actualOldOrdinaryWilsonConeκ432,c,actualOldOrdinaryWilsonConeC432]
    constructor
    · positivity
    · have hπ:1<Real.pi:=by linarith [Real.pi_gt_three]
      apply (div_le_iff₀ (by norm_num:0<(808:ℝ))).mpr
      apply (div_le_iff₀ (by positivity:0<18*Real.pi^2)).mpr
      nlinarith [sq_nonneg (Real.pi-1)]
  have hYX:Y≤X:=(hcone.trans (mul_le_of_le_one_left hX.le hκ.2))
  have hv:‖A-B‖≤202*Y*(X+Y):=actualOldOrdinaryWilsonOmegaKVariation432 x y hX24 hy
  have hvar:‖A-B‖≤c*X^2/2:=by
    calc
      _≤202*Y*(X+Y):=hv
      _≤202*Y*(2*X):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _≤202*(k*X)*(2*X):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hcone (by norm_num)
      _=_:=by dsimp [k,actualOldOrdinaryWilsonConeκ432,c];ring
  have hr:=actualOldOrdinaryWilsonRealCone432 x hx
  have hb:c*X^2≤‖B‖:=by
    have h:=actualOldOrdinaryWilsonRealL1Square432 x
    calc
      _≤c*(4*∑i:Fin 4,(x i)^2):=mul_le_mul_of_nonneg_left h hc.le
      _=(2/(3*Real.pi)^2)*(∑i:Fin 4,(x i)^2):=by dsimp [c,actualOldOrdinaryWilsonConeC432];ring
      _≤B.re:=hr
      _≤_:=Complex.re_le_norm _
  have htri:‖B‖≤‖A‖+‖A-B‖:=by
    calc
      _=‖A-(A-B)‖:=by rw [show A-(A-B)=B by ring]
      _≤_:=norm_sub_le _ _
  change c*X^2/2≤‖A‖
  linarith [hb,hvar,htri]

theorem actualOldOrdinaryWilsonComplexConeKernel432(x y:Fin 4→ℝ)
    (hx:∀i,|x i|≤3*Real.pi/2)(hX:0<actualOldOrdinaryWilsonL1Real432 x)
    (hy:actualOldOrdinaryWilsonL1Real432 y≤1)
    (hcone:actualOldOrdinaryWilsonL1Real432 y≤actualOldOrdinaryWilsonConeκ432*actualOldOrdinaryWilsonL1Real432 x)
    (i:Fin 4):
    ‖actualOldOrdinaryBandKernelLiteral432 i (fun j=>(x j:ℂ)+(y j:ℂ)*Complex.I)‖≤
      8/(actualOldOrdinaryWilsonConeC432*actualOldOrdinaryWilsonL1Real432 x):=by
  let X:=actualOldOrdinaryWilsonL1Real432 x
  let Y:=actualOldOrdinaryWilsonL1Real432 y
  let c:=actualOldOrdinaryWilsonConeC432
  let q:HistMomentum:=fun j=>(x j:ℂ)+(y j:ℂ)*Complex.I
  have hc:0<c:=by dsimp [c,actualOldOrdinaryWilsonConeC432];positivity
  have hY:0≤Y:=by dsimp [Y,actualOldOrdinaryWilsonL1Real432];positivity
  have hk:actualOldOrdinaryWilsonConeκ432≤1:=by
    unfold actualOldOrdinaryWilsonConeκ432 actualOldOrdinaryWilsonConeC432
    apply (div_le_iff₀ (by norm_num:0<(808:ℝ))).mpr
    apply (div_le_iff₀ (by positivity:0<18*Real.pi^2)).mpr
    nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-1)]
  have hYX:Y≤X:=hcone.trans (mul_le_of_le_one_left hX.le hk)
  have hden:0<c*X^2/2:=by positivity
  have ha:=actualOldOrdinaryWilsonComplexConeLower432 x y hx hX hy hcone
  change c*X^2/2≤‖actualOldOrdinaryBandOmegaLiteral432 q+actualOldOrdinaryBandKLiteral432 q‖ at ha
  have hnum:‖Complex.sin (q i)‖≤4*X:=by
    have hs:=actualOldOrdinaryWilsonSinComplexChange432 (x i) (y i)
      ((actualOldOrdinaryWilsonL1Coord432 y i).trans hy)
    change ‖Complex.sin (q i)-(Real.sin (x i):ℂ)‖≤3*|y i| at hs
    calc
      _=‖Complex.sin (q i)-(Real.sin (x i):ℂ)+(Real.sin (x i):ℂ)‖:=by rw [sub_add_cancel]
      _≤3*|y i|+|x i|:=by
        apply (norm_add_le _ _).trans
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact add_le_add hs Real.abs_sin_le_abs
      _≤_:=by linarith [actualOldOrdinaryWilsonL1Coord432 x i,actualOldOrdinaryWilsonL1Coord432 y i]
  change ‖Complex.sin (q i)/(actualOldOrdinaryBandOmegaLiteral432 q+actualOldOrdinaryBandKLiteral432 q)‖≤_
  rw [norm_div]
  calc
    _≤(4*X)/(c*X^2/2):=by
      apply (div_le_div_of_nonneg_right hnum (hden.le.trans ha)).trans
      exact div_le_div_of_nonneg_left (by positivity) hden ha
    _=_:=by
      change (4*X)/(c*X^2/2)=8/(c*X)
      have hXp : 0 < X := hX
      field_simp [hc.ne', hXp.ne'] <;> ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonRealL1Square432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonComplexConeLower432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonComplexConeKernel432
