import ActualOldOrdinaryGramSpinGraphL2432
import ActualOldOrdinaryGramPrincipalRecovery432
import ActualOldOrdinaryGramBeforeLScalar432
import ActualOldOrdinaryAliasAugmentedSurjective432
/-! Quantitative original real augmented solve. The genuine
same alias t_l, fine occupied graph, coarse empty graph, and
compression target of p282. The actual solution a,b is the
same normal formula; pole-safe p390 and exact lower recovery
p391, then explicit before-L arithmetic. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 2500000

theorem actualOldOrdinaryGramAugmentedQuantitative432(L m:ℕ)(hL:0<L)(p:HistMomentum)
    (P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ)(H:Matrix (Fin 4) (Fin 4) ℂ)
    (X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)(Xc Y:Matrix (Fin 2) (Fin 2) ℂ)
    (hP:∀l a,P l*ᵥ actualOldOrdinarySpinJoin432 a (X l*ᵥ a)=actualOldOrdinarySpinJoin432 a (X l*ᵥ a))
    (hH:∀b,H*ᵥ actualOldOrdinaryCoarseEmptyJoin432 Y b=0)
    (hGraph:Xc=∑l,(actualOldOrdinaryVariableAliasT432 L m p l)^2•X l)
    (hUnit:IsUnit (1+Xc*Y).det)
    (r C D:ℝ)(hr:0≤r)(hC:1≤C)(hD:0≤D)(hY:Y=Xcᴴ)(hXY:Xc*Y=(r:ℂ)•1)
    (ht:actualOldOrdinaryVariableAliasT432 L m p (histPrincipalAlias L hL)≠0)
    (hTcap:actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryVariableAliasT432 L m p)≤C/Real.sqrt L)
    (hIcap:‖(actualOldOrdinaryVariableAliasT432 L m p (histPrincipalAlias L hL))⁻¹‖≤C*Real.sqrt L)
    (hDcap:D≤C*(L:ℝ))(hX:∀l,l≠histPrincipalAlias L hL→‖X l‖≤D)
    (x:ActualOldOrdinaryCompression432 L→ℂ):
    ∃(u:ActualOldOrdinaryFineSpin432 L→ℂ)(v:Fin 4→ℂ),
      actualOldOrdinaryCellAliasBandDiagonal432 L P*ᵥ u=u ∧ (1-H)*ᵥ v=v ∧
      actualOldOrdinaryVariableAFAlias432 L m p*ᵥ u+actualOldOrdinaryVariableAGAlias432 L m p*ᵥ v=x ∧
      actualOldOrdinaryGramL2Vec432 u+actualOldOrdinaryGramL2Vec432 v≤
        2*actualOldOrdinaryGramSolveConst432 C*(L:ℝ)*actualOldOrdinaryGramL2Vec432 x:=by
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let XX:=actualOldOrdinaryAliasGraphDiag432 X
  let U:=actualOldOrdinaryAliasGraphUp432 t
  let Down:=actualOldOrdinaryAliasGraphDown432 t
  let f:=fun r:HistAlias L×Fin 2=>x (.inl (actualOldOrdinaryActualFinePlusIndex432 L r.1 r.2))
  let g:=fun i:Fin 2=>x (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i))
  have hGc:Xc=Down*XX*U:=hGraph.trans (actualOldOrdinaryAliasGraphCompression432 X t).symm
  let b:=(1+Xc*Y)⁻¹*ᵥ(g-(Down*XX)*ᵥ f)
  let a:=f+(U*Y)*ᵥ b
  have hs:=actualOldOrdinaryAugmentedGraphVectorSolve432 XX U Down Xc Y hGc hUnit f g
  change a-(U*Y)*ᵥ b=f ∧ (Down*XX)*ᵥ a+b=g at hs
  let u:=actualOldOrdinaryFineGraphJoin432 L X a
  let v:=actualOldOrdinaryCoarseEmptyJoin432 Y b
  refine ⟨u,v,actualOldOrdinaryAliasFineGraphFixed432 L P X hP a,
    actualOldOrdinaryAliasCoarseEmptyFixed432 H Y hH b,?_,?_⟩
  · funext k
    cases k with
    | inl k=>
      let i:Fin 2:=⟨k.val.2.val,k.property⟩
      let l:=k.val.1
      have hk:k=actualOldOrdinaryActualFinePlusIndex432 L l i:=by apply Subtype.ext;apply Prod.ext <;> rfl
      rw [hk]
      change _=f (l,i)
      rw [actualOldOrdinaryActualAugmentedFinePlus432 L m p X Y a b l i]
      have hh:=congrFun hs.1 (l,i)
      change a (l,i)-((U*Y)*ᵥ b) (l,i)=f (l,i) at hh
      rw [←Matrix.mulVec_mulVec] at hh
      rw [actualOldOrdinaryAliasGraphUpRead432 t (Y*ᵥ b) l i] at hh
      exact hh
    | inr k=>
      let i:Fin 2:=⟨k.val.val-2,by have hh:=k.val.isLt;omega⟩
      have hk:k=actualOldOrdinaryActualCoarseMinusIndex432 i:=by
        apply Subtype.ext;apply Fin.ext
        change k.val.val=i.val+2
        dsimp [i];have hh:=k.property;omega
      rw [hk]
      change _=g i
      rw [actualOldOrdinaryActualAugmentedCoarseMinus432 L m p X Y a b i]
      have hh:=congrFun hs.2 i
      change ((Down*XX)*ᵥ a) i+b i=g i at hh
      rw [←Matrix.mulVec_mulVec,actualOldOrdinaryAliasGraphDownRead432 t _ i] at hh
      dsimp only [XX] at hh
      simp_rw [actualOldOrdinaryAliasGraphDiagRead432 X a] at hh
      exact hh
  · let T:=actualOldOrdinaryGramL2Vec432 t
    let I0:=‖(t (histPrincipalAlias L hL))⁻¹‖
    let F:=actualOldOrdinaryGramL2Vec432 f
    let G:=actualOldOrdinaryGramL2Vec432 g
    let R:=I0+T*D*(1+T*I0)
    let B:=G+R*F
    let A:=F+T*B
    have hT:0≤T:=actualOldOrdinaryGramL2VecNonneg432 t
    have hI:0≤I0:=norm_nonneg _
    have hF:0≤F:=actualOldOrdinaryGramL2VecNonneg432 _
    have hG:0≤G:=actualOldOrdinaryGramL2VecNonneg432 _
    have hB:0≤B:=by unfold B R;positivity
    have hA:0≤A:=by unfold A;positivity
    have hb:=actualOldOrdinaryGramPoleSafeCoarseSolve432 t X Xc Y (histPrincipalAlias L hL) ht
      hGraph r D hr hD hY hXY hUnit hX f g
    change actualOldOrdinaryGramL2Vec432 b≤B ∧ actualOldOrdinaryGramL2Vec432 (Y*ᵥ b)≤B at hb
    have ha:actualOldOrdinaryGramL2Vec432 a≤A:=by
      unfold a
      rw [←Matrix.mulVec_mulVec,show U=actualOldOrdinaryAliasGraphUp432 t from rfl]
      apply (actualOldOrdinaryGramL2VecAdd432 _ _).trans
      rw [actualOldOrdinaryGramAliasUpMatrixL2432]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hb.2 hT)
    have hXX:=actualOldOrdinaryGramPrincipalRecovery432 t X (histPrincipalAlias L hL) ht D hD hX a b g hs.2
    change actualOldOrdinaryGramL2Vec432 (XX*ᵥ a)≤D*actualOldOrdinaryGramL2Vec432 a+
      I0*(G+actualOldOrdinaryGramL2Vec432 b+T*D*actualOldOrdinaryGramL2Vec432 a) at hXX
    have hXX':actualOldOrdinaryGramL2Vec432 (XX*ᵥ a)≤D*A+I0*(G+B+T*D*A):=
      hXX.trans (add_le_add (mul_le_mul_of_nonneg_left ha hD)
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl _) hb.1)
          (mul_le_mul_of_nonneg_left ha (mul_nonneg hT hD))) hI))
    have hu:actualOldOrdinaryGramL2Vec432 u≤A+D*A+I0*(G+B+T*D*A):=by
      have hh:=actualOldOrdinaryGramFineGraphL2432 L X a
      change actualOldOrdinaryGramL2Vec432 u≤_ at hh
      exact (hh.trans (add_le_add ha hXX')).trans_eq (by ring)
    have hv:actualOldOrdinaryGramL2Vec432 v≤2*B:=by
      have hh:=actualOldOrdinaryGramCoarseEmptyL2432 Y b
      change actualOldOrdinaryGramL2Vec432 v≤_ at hh
      exact (hh.trans (add_le_add hb.1 hb.2)).trans_eq (by ring)
    have hLs:1≤(L:ℝ):=by exact_mod_cast hL
    have hS:1≤Real.sqrt (L:ℝ):=Real.le_sqrt_of_sq_le (by simpa using hLs)
    have hDcap':D≤C*(Real.sqrt (L:ℝ))^2:=by rw [Real.sq_sqrt (by positivity)];exact hDcap
    have hSc:=actualOldOrdinaryGramBeforeLScalar432 (Real.sqrt L) C T I0 D F G hS hC hT hI hD hF hG
      hTcap hIcap hDcap'
    change A+D*A+I0*(G+B+T*D*A)+2*B≤actualOldOrdinaryGramSolveConst432 C*(Real.sqrt L)^2*(F+G) at hSc
    rw [Real.sq_sqrt (by positivity)] at hSc
    have hfg:=actualOldOrdinaryGramCompressionCoordPrice432 L x
    change F≤_ ∧ G≤_ at hfg
    have hconst:0≤actualOldOrdinaryGramSolveConst432 C:=by
      unfold actualOldOrdinaryGramSolveConst432 actualOldOrdinaryGramSolveAConst432
        actualOldOrdinaryGramSolveBConst432 actualOldOrdinaryGramSolveRConst432
      have hC0:0≤C:=by linarith
      positivity
    calc
      _≤A+D*A+I0*(G+B+T*D*A)+2*B:=add_le_add hu hv
      _≤_:=hSc
      _≤actualOldOrdinaryGramSolveConst432 C*L*(actualOldOrdinaryGramL2Vec432 x+actualOldOrdinaryGramL2Vec432 x):=
        mul_le_mul_of_nonneg_left (add_le_add hfg.1 hfg.2) (by positivity)
      _=_:=by ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAugmentedQuantitative432
