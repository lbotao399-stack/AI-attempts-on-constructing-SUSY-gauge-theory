import ActualOldOrdinaryGramPoleSafeCoarseSolve432
/-! The actual original remaining lower equation pays the principal
fine minus coordinate through t0, not the divergent X0. Same
actual mask X_perp and exact full alias vector. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000
variable {A:Type*}[Fintype A][DecidableEq A]

def actualOldOrdinaryGramSingleSlice432(a₀:A)(q:Fin 2→ℂ):A×Fin 2→ℂ:=
  fun r=>if r.1=a₀ then q r.2 else 0

theorem actualOldOrdinaryGramSingleSliceNorm432(a₀:A)(q:Fin 2→ℂ):
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryGramSingleSlice432 a₀ q)=
      actualOldOrdinaryGramL2Vec432 q:=by
  have h:actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryGramSingleSlice432 a₀ q)^2=
      actualOldOrdinaryGramL2Vec432 q^2:=by
    rw [actualOldOrdinaryGramL2ProdSq432,Finset.sum_eq_single a₀]
    · simp [actualOldOrdinaryGramSingleSlice432]
    · intro a _ ha
      simp [actualOldOrdinaryGramSingleSlice432,ha,show (fun _:Fin 2=>(0:ℂ))=0 from rfl,actualOldOrdinaryGramL2VecZero432]
    · simp
  nlinarith [actualOldOrdinaryGramL2VecNonneg432 (actualOldOrdinaryGramSingleSlice432 a₀ q),
    actualOldOrdinaryGramL2VecNonneg432 q]

theorem actualOldOrdinaryGramDiagPrincipalSplit432(X:A→Matrix (Fin 2) (Fin 2) ℂ)
    (a₀:A)(f:A×Fin 2→ℂ):
    actualOldOrdinaryAliasGraphDiag432 X*ᵥ f=
      actualOldOrdinaryAliasGraphDiag432 (actualOldOrdinaryGramMaskGraph432 X a₀)*ᵥ f+
      actualOldOrdinaryGramSingleSlice432 a₀ (X a₀*ᵥ(fun j=>f (a₀,j))):=by
  funext r
  obtain ⟨a,i⟩:=r
  change (actualOldOrdinaryAliasGraphDiag432 X*ᵥ f) (a,i)=
    (actualOldOrdinaryAliasGraphDiag432 (actualOldOrdinaryGramMaskGraph432 X a₀)*ᵥ f) (a,i)+_
  rw [actualOldOrdinaryAliasGraphDiagRead432,actualOldOrdinaryAliasGraphDiagRead432]
  unfold actualOldOrdinaryGramMaskGraph432 actualOldOrdinaryGramSingleSlice432
  by_cases h:a=a₀
  · subst a;simp
  · simp [h]

theorem actualOldOrdinaryGramDownSingleSlice432(t:A→ℂ)(a₀:A)(q:Fin 2→ℂ):
    actualOldOrdinaryAliasGraphDown432 t*ᵥ(actualOldOrdinaryGramSingleSlice432 a₀ q)=t a₀•q:=by
  funext i
  rw [actualOldOrdinaryAliasGraphDownRead432]
  unfold actualOldOrdinaryGramSingleSlice432
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha;simp [ha]
  · simp

theorem actualOldOrdinaryGramPrincipalRecovery432(t:A→ℂ)(X:A→Matrix (Fin 2) (Fin 2) ℂ)
    (a₀:A)(ht:t a₀≠0)(D:ℝ)(hD:0≤D)(hX:∀a,a≠a₀→‖X a‖≤D)
    (f:A×Fin 2→ℂ)(b g:Fin 2→ℂ)
    (hLower:(actualOldOrdinaryAliasGraphDown432 t*actualOldOrdinaryAliasGraphDiag432 X)*ᵥ f+b=g):
    let T:=actualOldOrdinaryGramL2Vec432 t
    let I0:=‖(t a₀)⁻¹‖
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryAliasGraphDiag432 X*ᵥ f)≤
      D*actualOldOrdinaryGramL2Vec432 f+
      I0*(actualOldOrdinaryGramL2Vec432 g+actualOldOrdinaryGramL2Vec432 b+
        T*D*actualOldOrdinaryGramL2Vec432 f):=by
  let T:=actualOldOrdinaryGramL2Vec432 t
  let I0:=‖(t a₀)⁻¹‖
  let Down:=actualOldOrdinaryAliasGraphDown432 t
  let G:=actualOldOrdinaryAliasGraphDiag432 X
  let G₀:=actualOldOrdinaryAliasGraphDiag432 (actualOldOrdinaryGramMaskGraph432 X a₀)
  let v:=X a₀*ᵥ(fun i=>f (a₀,i))
  have hSplit:G*ᵥ f=G₀*ᵥ f+actualOldOrdinaryGramSingleSlice432 a₀ v:=
    actualOldOrdinaryGramDiagPrincipalSplit432 X a₀ f
  change (Down*G)*ᵥ f+b=g at hLower
  rw [←Matrix.mulVec_mulVec,hSplit,Matrix.mulVec_add,actualOldOrdinaryGramDownSingleSlice432] at hLower
  have hv:v=(t a₀)⁻¹•(g-b-Down*ᵥ(G₀*ᵥ f)):=by
    have he:t a₀•v=g-b-Down*ᵥ(G₀*ᵥ f):=by rw [←hLower];abel
    rw [←he,smul_smul,inv_mul_cancel₀ ht,one_smul]
  have hX₀(a:A):‖actualOldOrdinaryGramMaskGraph432 X a₀ a‖≤D:=by
    unfold actualOldOrdinaryGramMaskGraph432
    by_cases h:a=a₀
    · rw [if_pos h,norm_zero];exact hD
    · rw [if_neg h];exact hX a h
  have hG₀:actualOldOrdinaryGramL2Vec432 (G₀*ᵥ f)≤D*actualOldOrdinaryGramL2Vec432 f:=
    actualOldOrdinaryGramAliasDiagMatrixL2432 _ _ D hD hX₀
  have hDown:actualOldOrdinaryGramL2Vec432 (Down*ᵥ(G₀*ᵥ f))≤T*D*actualOldOrdinaryGramL2Vec432 f:=by
    exact (actualOldOrdinaryGramAliasDownMatrixL2432 t _).trans
      ((mul_le_mul_of_nonneg_left hG₀ (actualOldOrdinaryGramL2VecNonneg432 t)).trans_eq (by ring))
  have hvprice:actualOldOrdinaryGramL2Vec432 v≤
      I0*(actualOldOrdinaryGramL2Vec432 g+actualOldOrdinaryGramL2Vec432 b+T*D*actualOldOrdinaryGramL2Vec432 f):=by
    rw [hv,actualOldOrdinaryGramL2VecSmul432]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (actualOldOrdinaryGramL2VecSub432 (g-b) _).trans
      (add_le_add (actualOldOrdinaryGramL2VecSub432 g b) hDown)
  change actualOldOrdinaryGramL2Vec432 (G*ᵥ f)≤_
  rw [hSplit]
  exact (actualOldOrdinaryGramL2VecAdd432 _ _).trans
    (add_le_add hG₀ ((le_of_eq (actualOldOrdinaryGramSingleSliceNorm432 a₀ v)).trans hvprice))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramSingleSliceNorm432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramDiagPrincipalSplit432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramDownSingleSlice432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramPrincipalRecovery432
