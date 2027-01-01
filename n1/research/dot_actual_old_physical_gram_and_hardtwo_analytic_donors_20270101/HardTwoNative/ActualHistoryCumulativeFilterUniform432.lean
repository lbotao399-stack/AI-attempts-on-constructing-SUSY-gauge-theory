import ActualHistoryAliasWeightMass432
import ActualHistoryCumulativeExtraBoxPrice432

/-! Actual common power plus actual increment roster gives
uniform cumulative ordinary filter bound depending only on
the current coarsest smoothing J, not history depth. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistAliasFlip432 (P:ℕ)(l:HistAlias P):HistAlias P:=
  fun i=>⟨P-1-(l i).val,by have h:=(l i).isLt; omega⟩

theorem actualHistAliasFlipOffset432 (P:ℕ)(hP:P%2=1)(l:HistAlias P)(i:Fin 4):
    actualHistAliasRealOffset432 P (actualHistAliasFlip432 P l) i=
      -actualHistAliasRealOffset432 P l i:=by
  have hc:P=2*((P-1)/2)+1:=by omega
  have he:((P-1-(l i).val:ℕ):ℤ)-(((P-1)/2:ℕ):ℤ)=
      -((l i).val-(((P-1)/2:ℕ):ℤ)):=by omega
  unfold actualHistAliasRealOffset432 actualHistAliasOffset432 actualHistAliasFlip432
  push_cast
  exact_mod_cast he

theorem actualHistAliasFlipMomentum432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P):
    histAliasMomentum P (-p) (actualHistAliasFlip432 P l)= -histAliasMomentum P p l:=by
  have hPn:0<P:=by omega
  have hPc:(P:ℂ)≠0:=by exact_mod_cast hPn.ne'
  have hc:P=2*((P-1)/2)+1:=by omega
  funext i
  have he:((P-1-(l i).val:ℕ):ℤ)-(((P-1)/2:ℕ):ℤ)=
      -((l i).val-(((P-1)/2:ℕ):ℤ)):=by omega
  have hec:((P-1-(l i).val:ℕ):ℂ)-(((P-1)/2:ℕ):ℂ)=
      -((l i).val-(((P-1)/2:ℕ):ℂ)):=by exact_mod_cast he
  simp only [histAliasMomentum,actualHistAliasFlip432,Pi.neg_apply,hec]
  ring

theorem actualHistAliasFlipWeight432 (P J:ℕ)(hP:P%2=1)(l:HistAlias P):
    actualHistAliasWeight432 P J (actualHistAliasFlip432 P l)=actualHistAliasWeight432 P J l:=by
  simp [actualHistAliasWeight432,actualHistAliasFlipOffset432 P hP l,abs_neg]

def actualHistUniformFilterConstant432 (J:ℕ)(η:ℝ):ℝ:=
  Real.exp (4*η)*(Real.exp η*actualHistAliasLineConstant432 η)^(4*J)*
    actualHistAliasLineConstant432 η

theorem actualHistUniformFilterConstantNonnegative432 (J:ℕ)(η:ℝ):
    0≤actualHistUniformFilterConstant432 J η:=by
  unfold actualHistUniformFilterConstant432 actualHistAliasLineConstant432
  positivity

theorem actualHistAliasWeightNonnegative432 (P J:ℕ)(l:HistAlias P):
    0≤actualHistAliasWeight432 P J l:=Finset.prod_nonneg (fun i _=>by positivity)

theorem actualHistRosterFilterAliasUpper432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hOdd:r.width%2=1)
    (hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(l:HistAlias r.width)(i:Fin 4)(η:ℝ)(hη:0≤η)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η):
    ‖r.value (histAliasMomentum r.width p l)*histLine r.width (histAliasMomentum r.width p l) i‖≤
      actualHistUniformFilterConstant432 r.J η*(r.width:ℝ)*
        actualHistAliasWeight432 r.width r.J l:=by
  let k:=histAliasMomentum r.width p l
  let w:=actualHistAliasWeight432 r.width r.J l
  let c:=actualHistAliasLineConstant432 η
  have hc:0≤c:=by unfold c actualHistAliasLineConstant432; positivity
  have hPr:0<(r.width:ℝ):=by exact_mod_cast hR.1
  have hline:=actualHistAliasLineDecay432 r.width hOdd p l i η hη (hx i) (hy i)
  have hL:‖histLine r.width k i‖≤c*(r.width:ℝ):=by
    apply (div_le_iff₀ hPr).mp
    apply hline.trans
    apply (div_le_iff₀ (by positivity : 0<1+|actualHistAliasRealOffset432 r.width l i|)).mpr
    change c≤c*(1+|actualHistAliasRealOffset432 r.width l i|)
    nlinarith [mul_nonneg hc (abs_nonneg (actualHistAliasRealOffset432 r.width l i))]
  have hCommon:=actualHistCommonBoxAliasDecay432 r.width r.J hOdd p l η hη hx hy
  have hExtra:‖r.extraValue k‖≤Real.exp (4*η):=
    (actualHistBoxRosterExtraAliasPrice432 r hR hM p l η hη hy).1
  change ‖(histBox r.width k^r.J*r.extraValue k)*histLine r.width k i‖≤_
  rw [norm_mul,norm_mul]
  calc
    _≤(((Real.exp η*c)^(4*r.J)*w)*Real.exp (4*η))*(c*(r.width:ℝ)):=
      mul_le_mul (mul_le_mul hCommon hExtra (norm_nonneg _) (mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le hc) _) (by dsimp [w,actualHistAliasWeight432]; apply Finset.prod_nonneg; intro i hi; positivity)))
        hL (norm_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le hc) _) (by dsimp [w,actualHistAliasWeight432]; apply Finset.prod_nonneg; intro i hi; positivity)) (Real.exp_pos _).le)
    _=_:=by unfold actualHistUniformFilterConstant432 c w; ring

theorem actualHistRosterFilterAliasReverseUpper432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hOdd:r.width%2=1)
    (hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(l:HistAlias r.width)(i:Fin 4)(η:ℝ)(hη:0≤η)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η):
    ‖r.value (-histAliasMomentum r.width p l)*histLine r.width (-histAliasMomentum r.width p l) i‖≤
      actualHistUniformFilterConstant432 r.J η*(r.width:ℝ)*
        actualHistAliasWeight432 r.width r.J l:=by
  have h:=actualHistRosterFilterAliasUpper432 r hR hOdd hM (-p)
    (actualHistAliasFlip432 r.width l) i η hη (by simpa using hx) (by simpa using hy)
  rw [actualHistAliasFlipMomentum432 r.width hOdd,actualHistAliasFlipWeight432 r.width r.J hOdd] at h
  exact h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistRosterFilterAliasUpper432
#print axioms Step17Source.Occupied.HardTwo.actualHistRosterFilterAliasReverseUpper432
