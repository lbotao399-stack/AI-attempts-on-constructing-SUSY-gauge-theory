import ActualOldOrdinaryGramL2Dot432
import ActualOldOrdinaryAliasParseval432
import ActualOldOrdinaryCompressionDFTInverse432
/-! Actual physical full-spin and compressed positive/negative
cell transforms are unitary on the real momentum slice. Use
already strict exact scalar alias star and true matrix inverses;
no complex momentum adjoint substitution. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryGramSpinDFTStar432(L:ℕ)(p:HistMomentum)(hp:∀i,conj (p i)=p i):
    (actualOldOrdinarySpinCellDFT432 L p)ᴴ=actualOldOrdinarySpinCellIDFT432 L p:=by
  ext l r
  unfold actualOldOrdinarySpinCellDFT432 actualOldOrdinarySpinCellIDFT432
  rw [Matrix.conjTranspose_apply]
  by_cases h:l.2=r.2
  · rw [if_pos h.symm,if_pos h]
    exact actualOldOrdinaryScalarCellDFTRealStar432 L p hp l.1 r.1
  · simp [h,Ne.symm h]

theorem actualOldOrdinaryGramCompressionDFTStar432(L:ℕ)(p:HistMomentum)(hp:∀i,conj (p i)=p i):
    (actualOldOrdinaryCompressionDFT432 L p)ᴴ=actualOldOrdinaryCompressionIDFT432 L p:=by
  ext i j
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      change conj (actualOldOrdinarySpinCellDFT432 L p j.val i.val)=actualOldOrdinarySpinCellIDFT432 L p i.val j.val
      exact congrFun (congrFun (actualOldOrdinaryGramSpinDFTStar432 L p hp) i.val) j.val
    | inr j=>simp [Matrix.conjTranspose_apply,actualOldOrdinaryCompressionDFT432,actualOldOrdinaryCompressionIDFT432]
  | inr i=>
    cases j with
    | inl j=>simp [Matrix.conjTranspose_apply,actualOldOrdinaryCompressionDFT432,actualOldOrdinaryCompressionIDFT432]
    | inr j=>
      change conj (if j=i then (1:ℂ) else 0)=if i=j then 1 else 0
      by_cases h:i=j
      · subst j; simp
      · simp [h,Ne.symm h]

theorem actualOldOrdinaryGramUnitaryL2432{I:Type*}[Fintype I][DecidableEq I]
    (V:Matrix I I ℂ)(h:Vᴴ*V=1)(x:I→ℂ):
    actualOldOrdinaryGramL2Vec432 (V*ᵥ x)=actualOldOrdinaryGramL2Vec432 x:=by
  have hh:=actualOldOrdinaryGramL2DotAdjoint432 V (V*ᵥ x) x
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec] at hh
  rw [actualOldOrdinaryGramL2DotSelf432,actualOldOrdinaryGramL2DotSelf432] at hh
  have he:actualOldOrdinaryGramL2Vec432 (V*ᵥ x)^2=actualOldOrdinaryGramL2Vec432 x^2:=by exact_mod_cast hh
  nlinarith [actualOldOrdinaryGramL2VecNonneg432 (V*ᵥ x),actualOldOrdinaryGramL2VecNonneg432 x]

theorem actualOldOrdinaryGramCompressionL2432(L:ℕ)(hL:0<L)(p:HistMomentum)(hp:∀i,conj (p i)=p i)
    (x:ActualOldOrdinaryCompression432 L→ℂ):
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryCompressionDFT432 L p*ᵥ x)=
      actualOldOrdinaryGramL2Vec432 x ∧
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryCompressionIDFT432 L p*ᵥ x)=
      actualOldOrdinaryGramL2Vec432 x:=by
  have h:=actualOldOrdinaryGramCompressionDFTStar432 L p hp
  have hi:=actualOldOrdinaryCompressionDFTInverse432 L hL p
  constructor
  · apply actualOldOrdinaryGramUnitaryL2432
    rw [h];exact hi.1
  · apply actualOldOrdinaryGramUnitaryL2432
    rw [←h,Matrix.conjTranspose_conjTranspose]
    rw [h];exact hi.2
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramSpinDFTStar432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramCompressionDFTStar432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramUnitaryL2432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramCompressionL2432
