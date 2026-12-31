import ActualHistoryCumulativeBoxRosterWidth432
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Literal finite-sum probability bound at complex momentum.
No sine quotient at zeros. The extra-box roster then consumes
one finite exponential price independent of history depth. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistExpLinearNorm432 (c:ℝ)(z:ℂ):
    ‖Complex.exp (Complex.I*(c:ℂ)*z)‖=Real.exp (-c*z.im):=by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

theorem actualHistExpLinearCap432 (c M:ℝ)(z:ℂ)(hc:|c|≤M):
    ‖Complex.exp (Complex.I*(c:ℂ)*z)‖≤Real.exp (M*|z.im|):=by
  rw [actualHistExpLinearNorm432]
  apply Real.exp_le_exp.mpr
  calc
    -c*z.im≤|-c*z.im|:=le_abs_self _
    _=|c| * |z.im|:=by rw [abs_mul,abs_neg]
    _≤M*|z.im|:=mul_le_mul_of_nonneg_right hc (abs_nonneg _)

theorem actualHistLineProbabilityCap432 (L:ℕ)(p:HistMomentum)(i:Fin 4):
    ‖histLine L p i‖≤(L:ℝ)*Real.exp ((L:ℝ)*|(p i).im|):=by
  unfold histLine
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑j:Fin L,Real.exp ((L:ℝ)*|(p i).im|):=by
      apply Finset.sum_le_sum
      intro j _
      have hj:|(j.val:ℝ)|≤L:=by
        rw [abs_of_nonneg (by positivity : (0:ℝ)≤j.val)]
        exact_mod_cast j.isLt.le
      simpa only [Complex.ofReal_natCast] using
        actualHistExpLinearCap432 (j.val:ℝ) L (p i) hj
    _=_:=by simp [nsmul_eq_mul]

theorem actualHistBoxCenterAbs432 (L:ℕ)(j:Fin L):
    |(j.val:ℝ)-(((L-1)/2:ℕ):ℝ)|≤L:=by
  have hj:(j.val:ℝ)≤L:=by exact_mod_cast j.isLt.le
  have hc:((((L-1)/2:ℕ):ℝ))≤L:=by exact_mod_cast (show (L-1)/2≤L by omega)
  exact abs_le.mpr ⟨by linarith [show (0:ℝ)≤j.val by positivity],
    by linarith [show (0:ℝ)≤(((L-1)/2:ℕ):ℝ) by positivity]⟩

theorem actualHistBoxCoordProbabilityCap432 (L:ℕ)(hL:0<L)(z:ℂ):
    ‖actualHistBoxCoord432 L z‖≤Real.exp ((L:ℝ)*|z.im|):=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  unfold actualHistBoxCoord432
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hLr).mpr
  calc
    _≤∑j:Fin L,‖Complex.exp
        (Complex.I*((j.val:ℂ)-(((L-1)/2:ℕ):ℂ))*z)‖:=norm_sum_le _ _
    _≤∑j:Fin L,Real.exp ((L:ℝ)*|z.im|):=by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Complex.ofReal_sub,Complex.ofReal_natCast] using
        actualHistExpLinearCap432 ((j.val:ℝ)-(((L-1)/2:ℕ):ℝ)) L z
          (actualHistBoxCenterAbs432 L j)
    _=_:=by simp [nsmul_eq_mul,mul_comm]

theorem actualHistBoxProbabilityCap432 (L:ℕ)(hL:0<L)(p:HistMomentum):
    ‖histBox L p‖≤Real.exp ((L:ℝ)*∑i:Fin 4,|(p i).im|):=by
  change ‖∏i:Fin 4,actualHistBoxCoord432 L (p i)‖≤_
  rw [norm_prod,Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod (fun i _=>norm_nonneg _) (fun i _=>actualHistBoxCoordProbabilityCap432 L hL (p i))

theorem actualHistAliasImag432 (P:ℕ)(hP:0<P)(p:HistMomentum)(l:HistAlias P)(i:Fin 4):
    (histAliasMomentum P p l i).im=(p i).im/(P:ℝ):=by
  simp [histAliasMomentum,Complex.div_natCast_im,Complex.mul_im]

theorem actualHistBoxAliasProbabilityCap432 (n P:ℕ)(hn:0<n)(hP:0<P)
    (p:HistMomentum)(l:HistAlias P)(η:ℝ)(hη:0≤η)(hp:∀i,|(p i).im|≤η):
    ‖histBox n (histAliasMomentum P p l)‖≤Real.exp (4*η*(n:ℝ)/(P:ℝ)):=by
  have hPr:0<(P:ℝ):=by exact_mod_cast hP
  apply (actualHistBoxProbabilityCap432 n hn _).trans
  apply Real.exp_le_exp.mpr
  have hsum:(∑i:Fin 4,|(histAliasMomentum P p l i).im|)≤4*η/(P:ℝ):=by
    calc
      _≤∑i:Fin 4,η/(P:ℝ):=by
        apply Finset.sum_le_sum
        intro i _
        rw [actualHistAliasImag432 P hP p l i,abs_div,abs_of_pos hPr]
        exact div_le_div_of_nonneg_right (hp i) hPr.le
      _=_:=by simp [nsmul_eq_mul,mul_div_assoc]
  calc
    _≤(n:ℝ)*(4*η/(P:ℝ)):=mul_le_mul_of_nonneg_left hsum (by positivity)
    _=_:=by ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistBoxAliasProbabilityCap432
