import ActualOldE2TraceNativeSpinColorPrice432

/-! Actual old E2 ordinary row and ordered three-letter
source, fixed physical beta,h,t. Full positive grouped strike
root can be used before summing row and triple labels.
Charge is the actual onsite signed permutation; the internal
charge slot never contributes a second independent site.
Source-only; no chronological integrated component claim. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]{k:ℕ}

theorem actualOldChargeSpinColumnMass432(i:Fin 4):
    ∑j:Fin 4,‖chargeSpin j i‖=1:=by
  fin_cases i <;>
    norm_num [chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_succ]

/-- Actual charge at one source slot l: exactly one onsite
same-color unit magnitude partner. This finite sum is one
even at arbitrary physical volume, not 12 times site count. -/
theorem actualOldChargeColumnMass432(l:Slot n):
    ∑j:Slot n,‖charge j l‖=1:=by
  classical
  rcases l with ⟨x,⟨i,a⟩⟩
  simp only [Slot,Fintype.sum_prod_type,charge,liftSpin]
  rw [Finset.sum_eq_single x]
  · simp_rw [eq_self_iff_true,true_and]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · simp only [eq_self_iff_true,if_true]
      exact actualOldChargeSpinColumnMass432 i
    · intro b _ h
      simp [h]
    · simp
  · intro y _ h
    simp [h]
  · simp

theorem actualOldE2RowRawWeightedPoint432
    (β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (U:Config n)(x:Site n)(α:Fin 2)(ν:Fin 4)(a:Fin 3)(b:Fin 2)
    (i:Slot n)(d:ActualOldFullGroupedDegreeLabel432 n k):
    h*‖actualOldEquationPathCoeff β h t U x α
      (.e2Row ν a b i (actualOldFullGroupedDegreeDecode432 d))‖≤
      (2/(β*t))*‖actualOldTrueGroupedDPathSiteStrike U x ν a x i.1
        (actualOldFullGroupedDegreeDecode432 d) (originalMinusIndex b,a) i.2‖:=by
  unfold actualOldEquationPathCoeff
  split
  · simp only [norm_neg,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hβ,abs_of_pos (mul_pos hh ht)]
    calc
      _≤h*(1/(h*t)*1*(2/β)*‖actualOldTrueGroupedDPathSiteStrike U x ν a x i.1
        (actualOldFullGroupedDegreeDecode432 d) (originalMinusIndex b,a) i.2‖):=by
        gcongr
        exact actualOldGammaSpinEntryBound432 ν _ _
      _=_:=by field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring
  · simp
    positivity

/-- The actual ordered triple has one local output i, one
ordinary internal charge link j→l, one true rooted Ddot
coefficient l→q. Physical h³ removes h only ONCE, giving
h²/(βt) and the actual charge coefficient norm. -/
theorem actualOldE2TripleRawWeightedPoint432
    (β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (U:Config n)(x:Site n)(α:Fin 2)(ν:Fin 4)
    (i j l q:Slot n)(d:ActualOldFullGroupedDegreeLabel432 n k):
    h^3*‖actualOldEquationPathCoeff β h t U x α
      (.e2Triple ν i j l q (actualOldFullGroupedDegreeDecode432 d))‖≤
      (h^2/(β*t))*
        ‖charge j l‖*‖actualOldTrueGroupedDPathSiteStrike U x ν i.2.2 l.1 q.1
          (actualOldFullGroupedDegreeDecode432 d) l.2 q.2‖:=by
  unfold actualOldEquationPathCoeff
  split
  · simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hβ,abs_of_pos (mul_pos hh ht)]
    calc
      _≤h^3*(1/β*(1/(h*t))*1*‖charge j l‖*
        ‖actualOldTrueGroupedDPathSiteStrike U x ν i.2.2 l.1 q.1
          (actualOldFullGroupedDegreeDecode432 d) l.2 q.2‖):=by
        gcongr
        exact actualOldGammaSpinEntryBound432 ν _ _
      _=_:=by field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring
  · simp
    positivity

/-- All actual possible internal charge partners of l are
priced once before signed cancellation; no independent site
or volume arises from the original triple's internal index. -/
theorem actualOldE2TripleChargeSum432
    (β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (U:Config n)(x:Site n)(α:Fin 2)(ν:Fin 4)
    (i l q:Slot n)(d:ActualOldFullGroupedDegreeLabel432 n k):
    (∑j:Slot n,h^3*‖actualOldEquationPathCoeff β h t U x α
      (.e2Triple ν i j l q (actualOldFullGroupedDegreeDecode432 d))‖)≤
      (h^2/(β*t))*
        ‖actualOldTrueGroupedDPathSiteStrike U x ν i.2.2 l.1 q.1
          (actualOldFullGroupedDegreeDecode432 d) l.2 q.2‖:=by
  classical
  calc
    _≤∑j:Slot n,(h^2/(β*t))*‖charge j l‖*
        ‖actualOldTrueGroupedDPathSiteStrike U x ν i.2.2 l.1 q.1
          (actualOldFullGroupedDegreeDecode432 d) l.2 q.2‖:=
      Finset.sum_le_sum fun j _=>actualOldE2TripleRawWeightedPoint432 β h t hβ hh ht
      U x α ν i j l q d
    _=_:=by rw [←Finset.sum_mul,←Finset.mul_sum,actualOldChargeColumnMass432]; ring

end
end XuGap.ActualMicroscopicRowsU01
