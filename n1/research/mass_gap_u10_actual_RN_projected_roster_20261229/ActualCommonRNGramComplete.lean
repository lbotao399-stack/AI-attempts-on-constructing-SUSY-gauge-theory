import XuGap.ActualCommonRNFreeGram
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable (G:ℕ→ℕ→ℂ)
  (hH:∀ i j,conj (G i j)=G j i)
  (hP:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re)

def actualGramSeminorm:SeminormedAddCommGroup (ℕ→₀ℂ):=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ (actualFreeGramCore G hH hP)

def actualGramPreInner:
    letI := actualGramSeminorm G hH hP
    InnerProductSpace ℂ (ℕ→₀ℂ):=by
  letI c:=actualFreeGramCore G hH hP
  letI :=actualGramSeminorm G hH hP
  letI : NormedSpace ℂ (ℕ→₀ℂ):=InnerProductSpace.Core.toSeminormedSpace
  exact {
    c with
    norm_sq_eq_re_inner:=fun x=>by
      change Real.sqrt ((actualFreeGramPair G x x).re)^2=(actualFreeGramPair G x x).re
      exact Real.sq_sqrt (actualFreeGramPair_nonnegative G hP x)
  }

/-- The canonical actual Gram fiber is the metric radical quotient
followed by Hilbert completion; no independent fiber has been chosen. -/
def actualGramFiber:Type:=
  letI:=actualGramSeminorm G hH hP
  UniformSpace.Completion (SeparationQuotient (ℕ→₀ℂ))

/-- Explicit original free roster image in the completed Gram fiber. -/
def actualGramFiberWord (a:ℕ→₀ℂ):actualGramFiber G hH hP:=
  letI:=actualGramSeminorm G hH hP
  (((SeparationQuotient.mk a):SeparationQuotient (ℕ→₀ℂ)):UniformSpace.Completion (SeparationQuotient (ℕ→₀ℂ)))

def actualGramFiberNorm:NormedAddCommGroup (actualGramFiber G hH hP):=by
  letI:=actualGramSeminorm G hH hP
  change NormedAddCommGroup (UniformSpace.Completion (SeparationQuotient (ℕ→₀ℂ)))
  infer_instance

theorem actualGramFiber_dense:
    letI:=actualGramFiberNorm G hH hP
    DenseRange (fun a:ℕ→₀ℂ=>actualGramFiberWord G hH hP a):=by
  letI:=actualGramFiberNorm G hH hP
  intro h
  letI:=actualGramSeminorm G hH hP
  change h∈closure (range (fun a:ℕ→₀ℂ=>(((SeparationQuotient.mk a):SeparationQuotient (ℕ→₀ℂ)):UniformSpace.Completion (SeparationQuotient (ℕ→₀ℂ)))))
  have hr:range (fun a:ℕ→₀ℂ=>(((SeparationQuotient.mk a):SeparationQuotient (ℕ→₀ℂ)):UniformSpace.Completion (SeparationQuotient (ℕ→₀ℂ))))=
    range (fun q:SeparationQuotient (ℕ→₀ℂ)=>(q:UniformSpace.Completion (SeparationQuotient (ℕ→₀ℂ)))):=by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨SeparationQuotient.mk a,rfl⟩
    · rintro ⟨q,rfl⟩
      obtain ⟨a,rfl⟩:=SeparationQuotient.surjective_mk q
      exact ⟨a,rfl⟩
  rw [hr]
  exact UniformSpace.Completion.denseRange_coe h

#print axioms XuGap.actualGramPreInner
#print axioms XuGap.actualGramFiberWord
#print axioms XuGap.actualGramFiber_dense
end XuGap
