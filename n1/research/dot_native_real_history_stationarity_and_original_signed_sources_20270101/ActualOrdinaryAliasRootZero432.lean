import ActualOrdinaryRegularDualColumnSymbol432
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Ring.GeomSum

/-! Literal nonprincipal centered box filter zero. No hB filter premise:
actual integer alias difference lies strictly within one period and
is nonzero, so geometric root sum vanishes even with centered phase.
Source-only. Higher analytic order J follows from the actual J-fold
factor and holomorphic finite trigonometric polynomial, not here. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

private theorem aliasIntegerNotMultiple (L:ℕ)(hL:0<L)(d:ℤ)
    (hd:d≠0)(hlo:-(L:ℤ)<d)(hhi:d<(L:ℤ)):
    ¬(L:ℤ)∣d:=by
  intro h
  by_cases hp:0≤d
  · exact hd (Int.eq_zero_of_dvd_of_nonneg_of_lt hp hhi h)
  · have hn:0≤-d:=by omega
    have hnn:-d<(L:ℤ):=by omega
    have hz:-d=0:=Int.eq_zero_of_dvd_of_nonneg_of_lt hn hnn (dvd_neg.mpr h)
    omega

private theorem aliasRootSum (L:ℕ)(hL:0<L)(d c:ℤ)
    (hd:d≠0)(hlo:-(L:ℤ)<d)(hhi:d<(L:ℤ)):
    (∑j:Fin L,Complex.exp (Complex.I*((j.val:ℂ)-(c:ℂ))*
      ((2*Real.pi:ℂ)*(d:ℂ)/(L:ℂ))))=0:=by
  classical
  let k:ℂ:=(2*Real.pi:ℂ)*(d:ℂ)/(L:ℂ)
  let ζ:=Complex.exp (Complex.I*k)
  have hLc:(L:ℂ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  have hp:(2*Real.pi:ℂ)*Complex.I≠0:=by
    exact mul_ne_zero (by exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero)) Complex.I_ne_zero
  have hm:(L:ℂ)*(Complex.I*k)=(d:ℂ)*(2*Real.pi:ℂ)*Complex.I:=by
    dsimp [k]
    field_simp [hLc] <;> ring
  have hpow:ζ^L=1:=by
    dsimp [ζ]
    rw [←Complex.exp_nat_mul,hm,mul_assoc,Complex.exp_int_mul,Complex.exp_two_pi_mul_I]
    <;> simp
  have hne:ζ≠1:=by
    intro h
    obtain ⟨q,hq⟩:=Complex.exp_eq_one_iff.mp h
    have he:(L:ℂ)*(Complex.I*k)=(L:ℂ)*((q:ℂ)*(2*Real.pi:ℂ)*Complex.I):=by
      rw [hq]; ring
    rw [hm] at he
    have hz:((d:ℂ)-(L:ℂ)*(q:ℂ))*((2*Real.pi:ℂ)*Complex.I)=0:=by
      linear_combination he
    have hsub:(d:ℂ)-(L:ℂ)*(q:ℂ)=0:=(mul_eq_zero.mp hz).resolve_right hp
    have hdq:d=(L:ℤ)*q:=by exact_mod_cast (sub_eq_zero.mp hsub)
    exact aliasIntegerNotMultiple L hL d hd hlo hhi ⟨q,hdq⟩
  have hgeom:(∑j:Fin L,ζ^j.val)=0:=by
    rw [Fin.sum_univ_eq_sum_range]
    have h:=geom_sum_mul ζ L
    rw [hpow,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  change (∑j:Fin L,Complex.exp (Complex.I*((j.val:ℂ)-(c:ℂ))*k))=0
  calc
    _=∑j:Fin L,Complex.exp (-Complex.I*(c:ℂ)*k)*ζ^j.val:=by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [ζ]
      rw [←Complex.exp_nat_mul,←Complex.exp_add]
      congr 1
      ring
    _=0:=by rw [←Finset.mul_sum,hgeom,mul_zero]

/-- Both actual signs at the nonprincipal alias, including the
negative momentum used by the analytic star (never Hermitian on the
complex strip). -/
theorem actualNonprincipalBoxZero (step:ActualOrdinaryHistoryStep)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL):
    histBox step.L (histAliasMomentum step.L 0 l)=0 ∧
      histBox step.L (-(histAliasMomentum step.L 0 l))=0:=by
  classical
  have hcoord:∃i:Fin 4,(l i).val≠(step.L-1)/2:=by
    by_contra! hn
    apply hl
    funext i
    apply Fin.ext
    exact hn i
  obtain ⟨i,hi⟩:=hcoord
  let c:ℤ:=((step.L-1)/2:ℕ)
  let d:ℤ:=((l i).val:ℤ)-c
  have d0:d≠0:=by dsimp [d,c]; omega
  have dlo:-(step.L:ℤ)<d:=by dsimp [d,c]; have h:=(l i).isLt; omega
  have dhi:d<(step.L:ℤ):=by dsimp [d,c]; have h:=(l i).isLt; omega
  have hp:histAliasMomentum step.L 0 l i=(2*Real.pi:ℂ)*(d:ℂ)/(step.L:ℂ):=by
    simp [histAliasMomentum,d,c]
    have hc : (((step.L-1)/2:ℕ):ℂ) = (((((step.L-1:ℕ):ℤ)/2):ℤ):ℂ) := by
      simpa only [Int.cast_natCast,Nat.cast_ofNat] using congrArg (fun n : ℤ => (n : ℂ)) (Int.natCast_div (step.L-1) 2)
    rw [hc]
  have hc : (c:ℂ) = (((step.L-1)/2:ℕ):ℂ) := by
    change (((((step.L-1)/2:ℕ):ℤ):ℂ)) = _
    simp only [Int.cast_natCast]
  constructor
  · unfold histBox
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hp]
    have hz:=aliasRootSum step.L step.hL d c d0 dlo dhi
    simpa only [hc,zero_div] using congrArg (fun z:ℂ=>z/(step.L:ℂ)) hz
  · unfold histBox
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change (∑j:Fin step.L,Complex.exp (Complex.I*((j.val:ℂ)-(((step.L-1)/2:ℕ):ℂ))*
      (-histAliasMomentum step.L 0 l i)))/(step.L:ℂ)=0
    rw [hp]
    have hneg: -((2*Real.pi:ℂ)*(d:ℂ)/(step.L:ℂ))=
      (2*Real.pi:ℂ)*((-d:ℤ):ℂ)/(step.L:ℂ):=by push_cast; ring
    rw [hneg]
    have hz:=aliasRootSum step.L step.hL (-d) c (neg_ne_zero.mpr d0) (by omega) (by omega)
    simpa only [hc,zero_div] using congrArg (fun z:ℂ=>z/(step.L:ℂ)) hz

/-- Actual ordinary J>0, nonprincipal harmonic rows vanish with
the real source filter; no external hB assumption. -/
theorem actualNonprincipalHarmonicZero_fromLiteralBox
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(hJ:0<step.J)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL):
    actualA0NonprincipalSymbol S step 0 l=0 ∧ actualTNonprincipalSymbol S step 0 l=0:=by
  apply actualNonprincipalHarmonicZero S step l
  unfold histLocalBoxPower
  rw [(actualNonprincipalBoxZero step l hl).2]
  exact zero_pow (Nat.ne_of_gt hJ)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualNonprincipalBoxZero
#print axioms Step17Source.Occupied.HardTwo.actualNonprincipalHarmonicZero_fromLiteralBox
