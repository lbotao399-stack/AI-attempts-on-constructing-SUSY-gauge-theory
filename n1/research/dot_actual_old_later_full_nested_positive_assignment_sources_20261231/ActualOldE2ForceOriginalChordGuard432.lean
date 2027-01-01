import ActualOldE2ForceActualWilsonIncidentPrice432
import ActualOldE2ForceIncidentSixRoster432

/-! Physical chord equality on actual SU2 and actual
positive plaquette. Direct true startup untouched flag
implies exact regular Wilson local magnitude, not a new
protected gate. Native source only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualNativeCollarCompensatedStartup
open XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldFundChordSquared432(u:SU2):
    ‖fundamental u-1‖^2=actualChordSquared (fundamental u):=by
  let A:=fundamental u
  have hForm:A=!![A 0 0,A 0 1;-star(A 0 1),star(A 0 0)]:=fundamental_form u
  have hSum:A+star A=(traceReal A:ℂ) • (1:Mat2):=by
    rw [hForm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [traceReal,Matrix.trace,Fin.sum_univ_two,Matrix.one_apply]
  have hEq:star (A-1)*(A-1)=(actualChordSquared A:ℂ) • (1:Mat2):=by
    calc
      _=star A*A-(A+star A)+1:=by simp [star_sub];noncomm_ring
      _=_:=by rw [fund_unitaryL u,hSum];unfold actualChordSquared;module
  have hNorm:=Matrix.l2_opNorm_conjTranspose_mul_self (A-1)
  change ‖star(A-1)*(A-1)‖=‖A-1‖*‖A-1‖ at hNorm
  rw [hEq,norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_one,mul_one] at hNorm
  have hPos:0≤actualChordSquared A:=by
    unfold actualChordSquared traceReal
    have hEnt:∀i:Fin 2,(A i i).re≤1:=fun i=>
      (Complex.re_le_norm _).trans ((actualOldFiniteMatrixEntryNorm432 A i i).trans
        (le_of_eq (unitary_norm _ (fund_unitaryL u))))
    simp [Matrix.trace,Fin.sum_univ_two]
    linarith [hEnt 0,hEnt 1]
  rw [abs_of_nonneg hPos] at hNorm
  rw [pow_two]
  exact hNorm.symm

def actualOldPlaquetteGroup432(U:Config n)(p:OldPlaquetteIndex n):SU2:=
  U (p.1,p.2.1)*U (advance p.1 p.2.1,p.2.2)*
    (U (advance p.1 p.2.2,p.2.1))⁻¹*(U (p.1,p.2.2))⁻¹

theorem actualOldPlaquetteGroupRead432(U:Config n)(p:OldPlaquetteIndex n):
    fundamental (actualOldPlaquetteGroup432 U p)=plaquette U p.1 p.2.1 p.2.2:=by
  simp [actualOldPlaquetteGroup432,fund_mul,fund_inv,plaquette]

theorem actualOldPlaquetteChordNorm432(U:Config n)(p:OldPlaquetteIndex n):
    ‖plaquette U p.1 p.2.1 p.2.2-1‖=
      Real.sqrt (actualChordSquared (plaquette U p.1 p.2.1 p.2.2)):=by
  rw [←actualOldPlaquetteGroupRead432]
  rw [←actualOldFundChordSquared432,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

/-- Actual original complete startup flag predicate fixes
untouched positive p chord≤t. The physical regulator is not
changed and the original true selected carrier still reads
same p. -/
theorem actualOldUntouchedPlaquetteNorm432(t:ℝ)(U:Config n)(p:OldPlaquetteIndex n)
    (hp:p.2.1<p.2.2)
    (h:¬actualOldStartupTouched432 (actualOldStartupFlags432 t U) p):
    ‖plaquette U p.1 p.2.1 p.2.2-1‖≤t:=by
  rw [actualOldPlaquetteChordNorm432]
  exact actualOldStartupUntouchedChord432 t U p hp h

variable {x:Site n}{k:ℕ}
/-- Literal protected startup flags at the same physical
t as normalization: no separate chord bound or z sign needed
for the actual forward Wilson mark. -/
theorem actualOldTrueStartupWilsonForwardPrice432
    (hn:1<n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)(r:ℕ)
    (U:Config n)(α:Fin 2)(ν:Fin 4)(a:Fin 3)(b:Fin 2)
    (p:OldPlaquetteIndex n)(hp:p∈actualOldPhysicalDensityHitRoster (x,ν))
    (hGood:¬actualOldStartupTouched432 (actualOldStartupFlags432 t U) p):
    h*‖actualOldCompleteRawMarkLocal432 (k:=k) β h t U α
      (.forceForward ν a b p hp
        (.wilson:ActualOldForceCarrier432 (actualOldStartupFlagGeometry432 t U r) p))‖≤
      (β+2*actualCollarSlope)/β:=by
  exact actualOldWilsonForceForwardProtected432 hn β h t hβ hh ht
    (by linarith [actualCollarSlope_nonnegative]) U α ν a b p hp
    (actualOldUntouchedPlaquetteNorm432 t U p (Finset.mem_filter.mp hp).2.1 hGood)

theorem actualOldTrueStartupWilsonBackwardPrice432
    (hn:1<n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)(r:ℕ)
    (U:Config n)(α:Fin 2)(ν:Fin 4)(a:Fin 3)(b:Fin 2)(c:Fin 3)
    (p:OldPlaquetteIndex n)(hp:p∈actualOldPhysicalDensityHitRoster (retreat x ν,ν))
    (hGood:¬actualOldStartupTouched432 (actualOldStartupFlags432 t U) p):
    h*‖actualOldCompleteRawMarkLocal432 (k:=k) β h t U α
      (.forceBackward ν a b c p hp
        (.wilson:ActualOldForceCarrier432 (actualOldStartupFlagGeometry432 t U r) p))‖≤
      (β+2*actualCollarSlope)/β:=by
  exact actualOldWilsonForceBackwardProtected432 hn β h t hβ hh ht
    (by linarith [actualCollarSlope_nonnegative]) U α ν a b c p hp
    (actualOldUntouchedPlaquetteNorm432 t U p (Finset.mem_filter.mp hp).2.1 hGood)

end
end XuGap.ActualMicroscopicRowsU01
