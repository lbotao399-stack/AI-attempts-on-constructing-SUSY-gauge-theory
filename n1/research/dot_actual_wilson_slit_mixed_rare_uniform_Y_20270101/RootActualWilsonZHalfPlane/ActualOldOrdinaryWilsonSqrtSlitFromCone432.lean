import ActualOldOrdinaryWilsonComplexConeKernel432
import ActualHistoryCenteredAliasGeometry432
/-! Same actual microscopic Wilson polynomial. Strict right-half-plane
on a width-independent coarse strip for ALL actual aliases, including
the principal alias. The square-root argument is not Ω+K. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1200000

def actualOldOrdinaryWilsonZLiteral432(q:HistMomentum):ℂ:=
  actualOldOrdinaryBandKLiteral432 q^2+∑i,Complex.sin (q i)^2

theorem actualOldOrdinaryWilsonOmegaSqChange432(x y:Fin 4→ℝ)
    (hx:actualOldOrdinaryWilsonL1Real432 x≤24)(hy:actualOldOrdinaryWilsonL1Real432 y≤1):
    ‖actualOldOrdinaryWilsonZLiteral432 (fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I)-
      actualOldOrdinaryWilsonZLiteral432 (fun i=>(x i:ℂ))‖≤
      140*actualOldOrdinaryWilsonL1Real432 x*actualOldOrdinaryWilsonL1Real432 y+
        76*actualOldOrdinaryWilsonL1Real432 y^2:=by
  let X:=actualOldOrdinaryWilsonL1Real432 x
  let Y:=actualOldOrdinaryWilsonL1Real432 y
  let q:HistMomentum:=fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I
  let p:HistMomentum:=fun i=>(x i:ℂ)
  let K:=actualOldOrdinaryBandKLiteral432 q
  let K0:=actualOldOrdinaryBandKLiteral432 p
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
  change ‖actualOldOrdinaryWilsonZLiteral432 q-actualOldOrdinaryWilsonZLiteral432 p‖≤140*X*Y+76*Y^2
  have he:actualOldOrdinaryWilsonZLiteral432 q-actualOldOrdinaryWilsonZLiteral432 p=
      K^2-K0^2+∑i:Fin 4,(Complex.sin (q i)^2-Complex.sin (p i)^2):=by
    dsimp [actualOldOrdinaryWilsonZLiteral432,K,K0]
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (by nlinarith [hKsq,hS])

theorem actualOldOrdinaryWilsonZReal432(x:Fin 4→ℝ):
    actualOldOrdinaryWilsonZLiteral432 (fun i=>(x i:ℂ))=(actualOldOrdinaryWilsonOmegaSqReal432 x:ℂ):=by
  unfold actualOldOrdinaryWilsonZLiteral432 actualOldOrdinaryWilsonOmegaSqReal432
  rw [actualOldOrdinaryWilsonRealK432]
  push_cast
  simp

theorem actualOldOrdinaryWilsonZRightHalf432(x y:Fin 4→ℝ)
    (hx:actualOldOrdinaryWilsonL1Real432 x≤24)
    (hy:actualOldOrdinaryWilsonL1Real432 y≤1/10000):
    1/2<(actualOldOrdinaryWilsonZLiteral432 (fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I)).re:=by
  let X:=actualOldOrdinaryWilsonL1Real432 x
  let Y:=actualOldOrdinaryWilsonL1Real432 y
  let P:=actualOldOrdinaryWilsonZLiteral432 (fun i=>(x i:ℂ))
  let Q:=actualOldOrdinaryWilsonZLiteral432 (fun i=>(x i:ℂ)+(y i:ℂ)*Complex.I)
  have hY:0≤Y:=by dsimp [Y,actualOldOrdinaryWilsonL1Real432];positivity
  have hX:0≤X:=by dsimp [X,actualOldOrdinaryWilsonL1Real432];positivity
  have hy1:actualOldOrdinaryWilsonL1Real432 y≤1:=hy.trans (by norm_num)
  have hv:‖Q-P‖≤140*X*Y+76*Y^2:=actualOldOrdinaryWilsonOmegaSqChange432 x y hx hy1
  have hxy:X*Y≤24*(1/10000:ℝ):=mul_le_mul hx hy hY (by norm_num)
  have hyy:Y^2≤(1/10000:ℝ)^2:=pow_le_pow_left₀ hY hy 2
  have hP:1≤P.re:=by
    dsimp [P]
    rw [actualOldOrdinaryWilsonZReal432,Complex.ofReal_re]
    exact actualOldOrdinaryWilsonOmegaRealLower432 x
  have hp: P.re-Q.re≤‖Q-P‖:=by
    have h:=Complex.re_le_norm (P-Q)
    rw [Complex.sub_re] at h
    rw [←norm_neg,neg_sub] at h
    exact h
  change 1/2<Q.re
  nlinarith [hv,hxy,hyy,hP,hp]

theorem actualOldOrdinaryWilsonSqrtSlitFromAlias432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (p:HistMomentum)(l:HistAlias L)(η:ℝ)(hη:0≤η)(hη1:4*η≤1/10000)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η):
    actualOldOrdinaryWilsonZLiteral432 (histAliasMomentum L p l)∈Complex.slitPlane:=by
  let q:=histAliasMomentum L p l
  let x:=fun j=>(q j).re
  let y:=fun j=>(q j).im
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hL1:1≤(L:ℝ):=by exact_mod_cast hL
  have hxq:∀j,|x j|≤3*Real.pi/2:=fun j=>actualHistAliasRealUpper432 L hodd p l j (hx j)
  have hyq:∀j,|y j|≤η/(L:ℝ):=by
    intro j
    dsimp [y,q]
    rw [actualHistAliasImag432 L hL p l j,abs_div,abs_of_pos hLr]
    exact div_le_div_of_nonneg_right (hy j) hLr.le
  have hx24:actualOldOrdinaryWilsonL1Real432 x≤24:=by
    unfold actualOldOrdinaryWilsonL1Real432
    calc
      _≤∑j:Fin 4,3*Real.pi/2:=Finset.sum_le_sum (fun j _=>hxq j)
      _≤_:=by simp [nsmul_eq_mul];linarith [Real.pi_lt_four]
  have hySmall:actualOldOrdinaryWilsonL1Real432 y≤1/10000:=by
    unfold actualOldOrdinaryWilsonL1Real432
    calc
      _≤∑j:Fin 4,η/(L:ℝ):=Finset.sum_le_sum (fun j _=>hyq j)
      _=4*η/(L:ℝ):=by simp [nsmul_eq_mul,mul_div_assoc]
      _≤4*η:=by apply (div_le_iff₀ hLr).mpr; nlinarith [mul_nonneg hη (sub_nonneg.mpr hL1)]
      _≤_:=hη1
  have hz:=actualOldOrdinaryWilsonZRightHalf432 x y hx24 hySmall
  have hq:(fun j => (x j:ℂ)+(y j:ℂ)*Complex.I)=q:=by
    funext j
    exact Complex.re_add_im (q j)
  rw [hq] at hz
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonOmegaSqChange432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonZRightHalf432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonSqrtSlitFromAlias432
