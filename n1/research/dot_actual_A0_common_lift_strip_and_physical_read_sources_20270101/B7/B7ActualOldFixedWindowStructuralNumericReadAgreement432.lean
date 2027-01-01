import OriginalActualSelectedGramWindowBinding851
import ActualChronologicalPhysicalHeldChart432
import B7ActualOldAffineCurrentWindowPhysicalRead432

/-! Original selected physical own-window agreement. Use the true
structural possible row incidence and the literal common window geometry.
A row whose possible selected support misses the entire window contributes
zero; no data-dependent zero test can delete a registered read. Local
rather than full-volume equality supplies actual Used principal
covariance and physical reconstruction. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualSelectedGramWindowBinding851
open scoped Matrix BigOperators
noncomputable section
variable {J G R:Type}[Fintype J][DecidableEq J][Fintype G][DecidableEq G][Fintype R]
variable (w:Windows J G)(A P:Rows G R)
variable (possible:R→G→Prop)
variable (hZero:∀r q,¬possible r q→w.coeff A r q=0∧w.coeff P r q=0)
variable (Q:Finset G)
variable (hL:∀q∈Q,∀r,possible r q→A.L r q=P.L r q)
variable (hF:∀q∈Q,∀r,possible r q→A.f r=P.f r)

theorem actualOldFixedWindowCoeffReadEq432(q:G)(hq:q∈Q)(r:R):
    w.coeff A r q=w.coeff P r q:=by
  by_cases hp:possible r q
  · simp [Windows.coeff,hL q hq r hp]
  · rw [(hZero r q hp).1,(hZero r q hp).2]

theorem actualOldFixedWindowFullGramReadEq432(q s:G)(hq:q∈Q)(hs:s∈Q):
    fullSelectedGram w A q s=fullSelectedGram w P q s:=by
  unfold fullSelectedGram
  simp_rw [actualOldFixedWindowCoeffReadEq432 w A P possible hZero Q hL q hq,
    actualOldFixedWindowCoeffReadEq432 w A P possible hZero Q hL s hs]

theorem actualOldFixedWindowFullSourceReadEq432(q:G)(hq:q∈Q):
    fullSelectedSource w A q=fullSelectedSource w P q:=by
  unfold fullSelectedSource
  apply Finset.sum_congr rfl
  intro r _
  by_cases hp:possible r q
  · rw [actualOldFixedWindowCoeffReadEq432 w A P possible hZero Q hL q hq r,hF q hq r hp]
  · rw [(hZero r q hp).1,(hZero r q hp).2,zero_mul,zero_mul]

theorem actualOldFixedWindowGramSourceReadEq432(i:J)(hi:w.patch i⊆Q):
    w.gram A i=w.gram P i∧w.source A i=w.source P i:=by
  constructor
  · ext x y
    rw [actualGramPrincipal,actualGramPrincipal]
    exact actualOldFixedWindowFullGramReadEq432 w A P possible hZero Q hL x y
      (hi x.property) (hi y.property)
  · funext x
    rw [actualSourceRestriction,actualSourceRestriction]
    exact actualOldFixedWindowFullSourceReadEq432 w A P possible hZero Q hL hF x (hi x.property)

theorem actualOldFixedWindowColMeanReadEq432(i:J)(hi:w.patch i⊆Q):
    w.col A i=w.col P i∧w.mean A i=w.mean P i:=by
  obtain ⟨hg,hf⟩:=actualOldFixedWindowGramSourceReadEq432 w A P possible hZero Q hL hF i hi
  have hc:w.col A i=w.col P i:=by unfold Windows.col;rw [hg]
  exact ⟨hc,by simp only [Windows.mean,hc,hf]⟩

/-- Every actual Used index needs only its OWN window in Q.
C_sym uses exactly the two own columns, not a principal
precision or new inverse. -/
theorem actualOldFixedUsedCovMeanReadEq432(U:Finset J)
    (hQ:∀i∈U,w.patch i⊆Q):
    (∀i∈U,∀j∈U,w.cov A i j=w.cov P i j)∧(∀i∈U,w.mean A i=w.mean P i):=by
  constructor
  · intro i hi j hj
    have hc1:=(actualOldFixedWindowColMeanReadEq432 w A P possible hZero Q hL hF i (hQ i hi)).1
    have hc2:=(actualOldFixedWindowColMeanReadEq432 w A P possible hZero Q hL hF j (hQ j hj)).1
    simp only [Windows.cov,Matrix.of_apply,Windows.entry,hc1,hc2]
  · intro i hi
    exact (actualOldFixedWindowColMeanReadEq432 w A P possible hZero Q hL hF i (hQ i hi)).2

section Physical
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (w0:Windows J (Link N.val×Fin 3))(A0 P0:Rows (Link N.val×Fin 3) R)
variable (g:ℝ)(Ubar Ubar':Config N.val)(UF UF':Config N.val)(frozen:Link N.val→Bool)
variable (z z':J→ℝ)(Used:Finset J)(Sraw:Finset (Link N.val))
variable (hMean:∀i∈Used,w0.mean A0 i=w0.mean P0 i)
variable (hUsed:∀i:J,(w0.loc i).1∈Sraw→i∈Used)
variable (hZ:∀i∈Used,z i=z' i)
variable (hCopy:∀e∈Sraw,frozen e=false→Ubar e=Ubar' e)
variable (hFrozen:∀e∈Sraw,frozen e=true→UF e=UF' e)

/-- Same physical actual raw matrix on every queried raw link
when its literal own mean source, active colors, copied field
and frozen UF are retained. The inactive tree components are
zero in both charts; no hidden independent Gaussian. -/
theorem actualOldFixedRawFieldAcrossRowsReadEq432(e:Link N.val)(he:e∈Sraw):
    actualHeldNativeField w0 A0 g Ubar UF frozen z e=
      actualHeldNativeField w0 P0 g Ubar' UF' frozen z' e:=by
  cases hf:frozen e
  · simp only [actualHeldNativeField,hf,Bool.false_eq_true,if_false]
    rw [hCopy e he hf]
    congr 2
    funext c
    unfold actualHeldCoordinate
    split
    · rename_i hx
      have hi:Classical.choose hx∈Used:=
        hUsed _ (by rw [congrArg Prod.fst (Classical.choose_spec hx)];exact he)
      rw [hMean _ hi,hZ _ hi]
    · rfl
  · simp [actualHeldNativeField,hf,hFrozen e he hf]

end Physical

end
end Step17Source.Occupied.Marked
