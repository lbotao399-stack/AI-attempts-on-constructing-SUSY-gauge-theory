import ActualOldOrdinaryGramPrincipalElimination432
import ActualOldOrdinaryGramCoarseGain432
import ActualOldOrdinaryGramAliasL2Maps432
/-! Quantitative pole-safe coarse normal solution for the original
alias augmented map. Constants are exact transfer norm T, principal
inverse I0, and nonprincipal graph cap D. The potentially divergent
principal graph is never given an upper bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 2000000
variable {A:Type*}[Fintype A][DecidableEq A]

theorem actualOldOrdinaryGramAliasUpMatrixL2432(t:A→ℂ)(q:Fin 2→ℂ):
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryAliasGraphUp432 t*ᵥ q)=
    actualOldOrdinaryGramL2Vec432 t*actualOldOrdinaryGramL2Vec432 q:=by
  rw [show actualOldOrdinaryAliasGraphUp432 t*ᵥ q=(fun r:A×Fin 2=>t r.1*q r.2) from by
    funext r;exact actualOldOrdinaryAliasGraphUpRead432 t q r.1 r.2]
  exact actualOldOrdinaryGramAliasUpL2432 t q

theorem actualOldOrdinaryGramAliasDownMatrixL2432(t:A→ℂ)(q:A×Fin 2→ℂ):
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryAliasGraphDown432 t*ᵥ q)≤
    actualOldOrdinaryGramL2Vec432 t*actualOldOrdinaryGramL2Vec432 q:=by
  rw [show actualOldOrdinaryAliasGraphDown432 t*ᵥ q=(fun i:Fin 2=>∑a:A,t a*q (a,i)) from by
    funext i;exact actualOldOrdinaryAliasGraphDownRead432 t q i]
  exact actualOldOrdinaryGramAliasDownL2432 t q

theorem actualOldOrdinaryGramAliasDiagMatrixL2432(X:A→Matrix (Fin 2) (Fin 2) ℂ)(q:A×Fin 2→ℂ)
    (D:ℝ)(hD:0≤D)(hX:∀a,‖X a‖≤D):
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryAliasGraphDiag432 X*ᵥ q)≤D*actualOldOrdinaryGramL2Vec432 q:=by
  rw [show actualOldOrdinaryAliasGraphDiag432 X*ᵥ q=
    (fun r:A×Fin 2=>(X r.1*ᵥ(fun j=>q (r.1,j))) r.2) from by
      funext r;exact actualOldOrdinaryAliasGraphDiagRead432 X q r.1 r.2]
  exact actualOldOrdinaryGramAliasDiagL2432 X q D hD hX

theorem actualOldOrdinaryGramPoleSafeCoarseSolve432(t:A→ℂ)(X:A→Matrix (Fin 2) (Fin 2) ℂ)
    (Xc Y:Matrix (Fin 2) (Fin 2) ℂ)(a₀:A)(ht:t a₀≠0)
    (hGraph:Xc=∑a:A,(t a)^2•X a)
    (r D:ℝ)(hr:0≤r)(hD:0≤D)(hY:Y=Xcᴴ)(hXY:Xc*Y=(r:ℂ)•1)
    (hUnit:IsUnit (1+Xc*Y).det)(hX:∀a,a≠a₀→‖X a‖≤D)
    (f:A×Fin 2→ℂ)(g:Fin 2→ℂ):
    let T:=actualOldOrdinaryGramL2Vec432 t
    let I0:=‖(t a₀)⁻¹‖
    let R:=I0+T*D*(1+T*I0)
    let G:=actualOldOrdinaryAliasGraphDiag432 X
    let Down:=actualOldOrdinaryAliasGraphDown432 t
    let b:=(1+Xc*Y)⁻¹*ᵥ(g-(Down*G)*ᵥ f)
    actualOldOrdinaryGramL2Vec432 b≤actualOldOrdinaryGramL2Vec432 g+R*actualOldOrdinaryGramL2Vec432 f ∧
    actualOldOrdinaryGramL2Vec432 (Y*ᵥ b)≤actualOldOrdinaryGramL2Vec432 g+R*actualOldOrdinaryGramL2Vec432 f:=by
  let T:=actualOldOrdinaryGramL2Vec432 t
  let I0:=‖(t a₀)⁻¹‖
  let R:=I0+T*D*(1+T*I0)
  let G:=actualOldOrdinaryAliasGraphDiag432 X
  let Down:=actualOldOrdinaryAliasGraphDown432 t
  let Up:=actualOldOrdinaryAliasGraphUp432 t
  let G₀:=actualOldOrdinaryAliasGraphDiag432 (actualOldOrdinaryGramMaskGraph432 X a₀)
  let W:=(1+Xc*Y)⁻¹
  let b:=W*ᵥ(g-(Down*G)*ᵥ f)
  let q:Fin 2→ℂ:=(t a₀)⁻¹•(fun i=>f (a₀,i))
  let v:=f-Up*ᵥ q
  let z:=g-(Down*G₀)*ᵥ v
  have hT:0≤T:=actualOldOrdinaryGramL2VecNonneg432 t
  have hI:0≤I0:=norm_nonneg _
  have hf:0≤actualOldOrdinaryGramL2Vec432 f:=actualOldOrdinaryGramL2VecNonneg432 _
  have hPrincipal:=actualOldOrdinaryGramPrincipalElimination432 t X Xc a₀ ht hGraph f
  have hEq:(Down*G)*ᵥ f=Xc*ᵥ q+(Down*G₀)*ᵥ v:=hPrincipal.2
  have hb:b=W*ᵥ z-W*ᵥ (Xc*ᵥ q):=by
    unfold b z
    rw [hEq,←Matrix.mulVec_sub]
    congr 1
    abel
  have hYb:Y*ᵥ b=Y*ᵥ (W*ᵥ z)-Y*ᵥ (W*ᵥ (Xc*ᵥ q)):=by
    rw [hb,Matrix.mulVec_sub]
  have hq:actualOldOrdinaryGramL2Vec432 q≤I0*actualOldOrdinaryGramL2Vec432 f:=by
    rw [show q=(t a₀)⁻¹•(fun i:Fin 2=>f (a₀,i)) from rfl,actualOldOrdinaryGramL2VecSmul432]
    exact mul_le_mul_of_nonneg_left (actualOldOrdinaryGramAliasSliceL2432 f a₀) hI
  have hv:actualOldOrdinaryGramL2Vec432 v≤(1+T*I0)*actualOldOrdinaryGramL2Vec432 f:=by
    calc
      _≤actualOldOrdinaryGramL2Vec432 f+actualOldOrdinaryGramL2Vec432 (Up*ᵥ q):=
        actualOldOrdinaryGramL2VecSub432 _ _
      _=actualOldOrdinaryGramL2Vec432 f+T*actualOldOrdinaryGramL2Vec432 q:=by rw [show Up=actualOldOrdinaryAliasGraphUp432 t from rfl,actualOldOrdinaryGramAliasUpMatrixL2432]
      _≤actualOldOrdinaryGramL2Vec432 f+T*(I0*actualOldOrdinaryGramL2Vec432 f):=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hq hT)
      _=_:=by ring
  have hX₀(a:A):‖actualOldOrdinaryGramMaskGraph432 X a₀ a‖≤D:=by
    unfold actualOldOrdinaryGramMaskGraph432
    by_cases h:a=a₀
    · rw [if_pos h,norm_zero];exact hD
    · rw [if_neg h];exact hX a h
  have hDv:actualOldOrdinaryGramL2Vec432 (G₀*ᵥ v)≤D*actualOldOrdinaryGramL2Vec432 v:=
    actualOldOrdinaryGramAliasDiagMatrixL2432 _ _ D hD hX₀
  have hDown:actualOldOrdinaryGramL2Vec432 ((Down*G₀)*ᵥ v)≤T*D*(1+T*I0)*actualOldOrdinaryGramL2Vec432 f:=by
    rw [←Matrix.mulVec_mulVec]
    calc
      _≤T*actualOldOrdinaryGramL2Vec432 (G₀*ᵥ v):=actualOldOrdinaryGramAliasDownMatrixL2432 _ _
      _≤T*(D*actualOldOrdinaryGramL2Vec432 v):=mul_le_mul_of_nonneg_left hDv hT
      _≤T*(D*((1+T*I0)*actualOldOrdinaryGramL2Vec432 f)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hD) hT
      _=_:=by ring
  have hz:actualOldOrdinaryGramL2Vec432 z≤actualOldOrdinaryGramL2Vec432 g+
       T*D*(1+T*I0)*actualOldOrdinaryGramL2Vec432 f:=
    (actualOldOrdinaryGramL2VecSub432 _ _).trans (add_le_add (le_refl _) hDown)
  have hc:=actualOldOrdinaryGramCoarseGain432 Xc Y r hr hY hXY hUnit z
  have hc':=actualOldOrdinaryGramCoarseGain432 Xc Y r hr hY hXY hUnit q
  change actualOldOrdinaryGramL2Vec432 b≤_ ∧ actualOldOrdinaryGramL2Vec432 (Y*ᵥ b)≤_
  constructor
  · rw [hb]
    calc
      _≤actualOldOrdinaryGramL2Vec432 (W*ᵥ z)+actualOldOrdinaryGramL2Vec432 (W*ᵥ (Xc*ᵥ q)):=
        actualOldOrdinaryGramL2VecSub432 _ _
      _≤actualOldOrdinaryGramL2Vec432 z+actualOldOrdinaryGramL2Vec432 q:=add_le_add hc.1 hc'.2.2.1
      _≤actualOldOrdinaryGramL2Vec432 g+T*D*(1+T*I0)*actualOldOrdinaryGramL2Vec432 f+I0*actualOldOrdinaryGramL2Vec432 f:=add_le_add hz hq
      _=_:=by dsimp [T,I0];ring
  · rw [hYb]
    calc
      _≤actualOldOrdinaryGramL2Vec432 (Y*ᵥ (W*ᵥ z))+actualOldOrdinaryGramL2Vec432 (Y*ᵥ (W*ᵥ (Xc*ᵥ q))):=
        actualOldOrdinaryGramL2VecSub432 _ _
      _≤actualOldOrdinaryGramL2Vec432 z+actualOldOrdinaryGramL2Vec432 q:=add_le_add hc.2.1 hc'.2.2.2
      _≤actualOldOrdinaryGramL2Vec432 g+T*D*(1+T*I0)*actualOldOrdinaryGramL2Vec432 f+I0*actualOldOrdinaryGramL2Vec432 f:=add_le_add hz hq
      _=_:=by dsimp [T,I0];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramPoleSafeCoarseSolve432
