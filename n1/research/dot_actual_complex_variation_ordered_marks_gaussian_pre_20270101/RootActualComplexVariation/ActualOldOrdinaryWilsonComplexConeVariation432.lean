import ActualOldOrdinaryWilsonRealCone432
import ActualOldOrdinaryWilsonComplexTrigBounds432
/-! Actual old Wilson Ω+K complex cone variation via direct
cos/sin Taylor bounds and principal square-root algebra. Constants
absolute, independent of width, finite alias, or spin history.
Separate analytic branch regularity remains. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1200000

def actualOldOrdinaryWilsonL1Real432(x:Fin 4→ℝ):ℝ:=∑i,|x i|

theorem actualOldOrdinaryWilsonL1Coord432(x:Fin 4→ℝ)(i:Fin 4):
    |x i|≤actualOldOrdinaryWilsonL1Real432 x:=by
  unfold actualOldOrdinaryWilsonL1Real432
  exact Finset.single_le_sum (fun j _=>abs_nonneg (x j)) (Finset.mem_univ i)

theorem actualOldOrdinaryWilsonKChange432(x y:Fin 4→ℝ)
    (hy:actualOldOrdinaryWilsonL1Real432 y≤1):
    ‖actualOldOrdinaryBandKLiteral432 (fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I)-
      actualOldOrdinaryBandKLiteral432 (fun i=>(x i:ℂ))‖≤
      2*actualOldOrdinaryWilsonL1Real432 x*actualOldOrdinaryWilsonL1Real432 y+
        actualOldOrdinaryWilsonL1Real432 y^2:=by
  let X:=actualOldOrdinaryWilsonL1Real432 x
  let Y:=actualOldOrdinaryWilsonL1Real432 y
  have hY:0≤Y:=by dsimp [Y,actualOldOrdinaryWilsonL1Real432];positivity
  have hX:0≤X:=by dsimp [X,actualOldOrdinaryWilsonL1Real432];positivity
  have he:actualOldOrdinaryBandKLiteral432 (fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I)-
      actualOldOrdinaryBandKLiteral432 (fun i=>(x i:ℂ))=
      -(∑i:Fin 4,(Complex.cos ((x i:ℂ)+(y i:ℂ)*Complex.I)-(Real.cos (x i):ℂ))):=by
    unfold actualOldOrdinaryBandKLiteral432
    simp only [Complex.ofReal_cos,Finset.sum_sub_distrib]
    ring
  rw [he,norm_neg]
  apply (norm_sum_le _ _).trans
  calc
    _≤∑i:Fin 4,(2*X+Y)*|y i|:=by
      apply Finset.sum_le_sum;intro i _
      have hyi:|y i|≤1:=(actualOldOrdinaryWilsonL1Coord432 y i).trans hy
      apply (actualOldOrdinaryWilsonCosComplexChange432 (x i) (y i) hyi).trans
      have hx:=actualOldOrdinaryWilsonL1Coord432 x i
      have hy:=actualOldOrdinaryWilsonL1Coord432 y i
      rw [←sq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg (y i)),mul_le_mul_of_nonneg_right hy (abs_nonneg (y i))]
    _=_:=by rw [←Finset.mul_sum];dsimp [X,Y,actualOldOrdinaryWilsonL1Real432];ring

theorem actualOldOrdinaryWilsonKRealNorm432(x:Fin 4→ℝ):
    ‖actualOldOrdinaryBandKLiteral432 (fun i=>(x i:ℂ))‖≤9:=by
  rw [actualOldOrdinaryWilsonRealK432,Complex.norm_real,Real.norm_eq_abs]
  unfold actualOldOrdinaryWilsonKReal432
  have hz:∀i:Fin 4,0≤1-Real.cos (x i)∧1-Real.cos (x i)≤2:=fun i=>
    ⟨sub_nonneg.mpr (Real.cos_le_one _),by linarith [Real.neg_one_le_cos (x i)]⟩
  have h0:0≤∑i:Fin 4,(1-Real.cos (x i)):=Finset.sum_nonneg (fun i _=>(hz i).1)
  have h1:(∑i:Fin 4,(1-Real.cos (x i)))≤8:=by
    calc _≤∑i:Fin 4,(2:ℝ):=Finset.sum_le_sum (fun i _=>(hz i).2)
         _=_:=by norm_num
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem actualOldOrdinaryComplexSqrtSquare432(z:ℂ):z.sqrt^2=z:=by
  unfold Complex.sqrt
  rw [←Complex.cpow_nat_mul]
  norm_num

theorem actualOldOrdinaryComplexSqrtReNonneg432(z:ℂ):0≤z.sqrt.re:=by
  rw [Complex.sqrt,Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

theorem actualOldOrdinaryWilsonOmegaKVariation432(x y:Fin 4→ℝ)
    (hx:actualOldOrdinaryWilsonL1Real432 x≤24)(hy:actualOldOrdinaryWilsonL1Real432 y≤1):
    ‖(actualOldOrdinaryBandOmegaLiteral432 (fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I)+
        actualOldOrdinaryBandKLiteral432 (fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I))-
      (actualOldOrdinaryBandOmegaLiteral432 (fun i=>(x i:ℂ))+
        actualOldOrdinaryBandKLiteral432 (fun i=>(x i:ℂ)))‖≤
      202*actualOldOrdinaryWilsonL1Real432 y*(actualOldOrdinaryWilsonL1Real432 x+
        actualOldOrdinaryWilsonL1Real432 y):=by
  let X:=actualOldOrdinaryWilsonL1Real432 x
  let Y:=actualOldOrdinaryWilsonL1Real432 y
  let q:HistMomentum:=fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I
  let p:HistMomentum:=fun i=>(x i:ℂ)
  let K:=actualOldOrdinaryBandKLiteral432 q
  let K0:=actualOldOrdinaryBandKLiteral432 p
  let O:=actualOldOrdinaryBandOmegaLiteral432 q
  let O0:=actualOldOrdinaryBandOmegaLiteral432 p
  have hX:0≤X:=by dsimp [X,actualOldOrdinaryWilsonL1Real432];positivity
  have hY:0≤Y:=by dsimp [Y,actualOldOrdinaryWilsonL1Real432];positivity
  have hK:‖K-K0‖≤2*X*Y+Y^2:=actualOldOrdinaryWilsonKChange432 x y hy
  have hK0:‖K0‖≤9:=actualOldOrdinaryWilsonKRealNorm432 x
  have hK1:‖K‖≤58:=by
    calc
      _=‖K-K0+K0‖:=by rw [sub_add_cancel]
      _≤‖K-K0‖+‖K0‖:=norm_add_le _ _
      _≤_:=by nlinarith [hK,hK0,mul_le_mul hx hy hY (by norm_num:0≤(24:ℝ)),
        mul_le_mul hy hy hY (by norm_num:0≤(1:ℝ))]
  have hKsq:‖K^2-K0^2‖≤67*(2*X*Y+Y^2):=by
    rw [show K^2-K0^2=(K-K0)*(K+K0) by ring,norm_mul,mul_comm]
    exact mul_le_mul ((norm_add_le _ _).trans (by linarith [hK1,hK0])) hK
      (norm_nonneg _) (by norm_num)
  have hs(i:Fin 4):‖Complex.sin (q i)-Complex.sin (p i)‖≤3*|y i|:=by
    have h:=actualOldOrdinaryWilsonSinComplexChange432 (x i) (y i)
      ((actualOldOrdinaryWilsonL1Coord432 y i).trans hy)
    simpa [q,p] using h
  have hs0(i:Fin 4):‖Complex.sin (p i)‖≤|x i|:=by
    change ‖Complex.sin (x i:ℂ)‖ ≤ |x i|
    rw [←Complex.ofReal_sin,Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_sin_le_abs
  have hss(i:Fin 4):‖Complex.sin (q i)+Complex.sin (p i)‖≤2*X+3*Y:=by
    have hq:‖Complex.sin (q i)‖≤|x i|+3*|y i|:=by
      calc
        _=‖Complex.sin (q i)-Complex.sin (p i)+Complex.sin (p i)‖:=by rw [sub_add_cancel]
        _≤_:=by linarith [(norm_add_le (Complex.sin (q i)-Complex.sin (p i)) (Complex.sin (p i))),hs i,hs0 i]
    exact (norm_add_le _ _).trans (by linarith [hq,hs0 i,actualOldOrdinaryWilsonL1Coord432 x i,
      actualOldOrdinaryWilsonL1Coord432 y i])
  have hS:‖∑i:Fin 4,(Complex.sin (q i)^2-Complex.sin (p i)^2)‖≤3*Y*(2*X+3*Y):=by
    apply (norm_sum_le _ _).trans
    calc
      _≤∑i:Fin 4,3*|y i| *(2*X+3*Y):=by
        apply Finset.sum_le_sum;intro i _
        rw [show Complex.sin (q i)^2-Complex.sin (p i)^2=
          (Complex.sin (q i)-Complex.sin (p i))*(Complex.sin (q i)+Complex.sin (p i)) by ring,norm_mul]
        exact mul_le_mul (hs i) (hss i) (norm_nonneg _) (by positivity)
      _=(∑i:Fin 4,3 * |y i|)*(2*X+3*Y):=by rw [Finset.sum_mul]
      _=_:=by rw [←Finset.mul_sum];rfl
  have hOs:O^2-O0^2=K^2-K0^2+∑i:Fin 4,(Complex.sin (q i)^2-Complex.sin (p i)^2):=by
    dsimp [O,O0,actualOldOrdinaryBandOmegaLiteral432,K,K0]
    rw [actualOldOrdinaryComplexSqrtSquare432,actualOldOrdinaryComplexSqrtSquare432,Finset.sum_sub_distrib]
    ring
  have hO0:1≤O0.re:=by
    dsimp [O0,p]
    rw [actualOldOrdinaryWilsonRealOmegaRe432]
    simpa using Real.sqrt_le_sqrt (actualOldOrdinaryWilsonOmegaRealLower432 x)
  have hO:0≤O.re:=actualOldOrdinaryComplexSqrtReNonneg432 _
  have hn:1≤‖O+O0‖:=by linarith [Complex.re_le_norm (O+O0),show (O+O0).re=O.re+O0.re by simp]
  have hOd:‖O-O0‖≤200*Y*(X+Y):=by
    calc
      _≤‖O-O0‖*‖O+O0‖:=by simpa using mul_le_mul_of_nonneg_left hn (norm_nonneg (O-O0))
      _=‖O^2-O0^2‖:=by rw [←norm_mul];congr 1;ring
      _≤67*(2*X*Y+Y^2)+3*Y*(2*X+3*Y):=by
        rw [hOs];exact (norm_add_le _ _).trans (add_le_add hKsq hS)
      _≤_:=by nlinarith [mul_nonneg hX hY,sq_nonneg Y]
  change ‖O+K-(O0+K0)‖≤_
  rw [show O+K-(O0+K0)=(O-O0)+(K-K0) by ring]
  exact (norm_add_le _ _).trans (by nlinarith [hOd,hK,mul_nonneg hX hY,sq_nonneg Y])
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryComplexSqrtSquare432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonOmegaKVariation432
