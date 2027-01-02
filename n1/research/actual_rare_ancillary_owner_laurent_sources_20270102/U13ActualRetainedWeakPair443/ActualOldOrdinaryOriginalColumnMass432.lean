import ActualOldOrdinaryOriginalColumnPathPrice432
/-! Exact finite original variable box complete positive column and
row price using a unique physical endpoint for each path label.
No volume factor. The common coarse root injective at N=L M. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable

theorem actualOldOrdinaryEndpointUniqueMass432{I P:Type}[Fintype I](f:I→P→Fin 3→ℝ≥0∞)
    (good:I→P→Prop)(F:P→ℝ≥0∞)(hu:∀i j p,good i p→good j p→i=j)
    (h:∀i p c,f i p c≤(if good i p then F p else 0)):
    (∑'i:I,∑'c:Fin 3,∑'p:P,f i p c)≤3*(∑'p:P,F p):=by
  classical
  calc
    _=∑'p:P,∑'i:I,∑'c:Fin 3,f i p c:=by
      calc
        _=∑'i:I,∑'p:P,∑'c:Fin 3,f i p c:=by apply tsum_congr;intro i;rw [ENNReal.tsum_comm]
        _=_:=by rw [ENNReal.tsum_comm]
    _≤∑'p:P,∑'i:I,∑'c:Fin 3,if good i p then F p else 0:=
      ENNReal.tsum_le_tsum (fun p=>ENNReal.tsum_le_tsum (fun i=>ENNReal.tsum_le_tsum (fun c=>h i p c)))
    _≤3*(∑'p:P,F p):=by
      rw [←ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases he:∃i,good i p
      · obtain ⟨i,hi⟩:=he
        simp only [tsum_fintype,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hj
          have hn:¬good j p:=fun h=>hj (hu j i p h hi)
          simp [hn]
        · simp
      · simp only [not_exists] at he
        simp [he]

theorem actualOldOrdinaryOriginalVariableColumnMass432{Read:Type}(N M L m:ℕ)[NeZero N][NeZero M]
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(ha:0≤a)(hL:0<L)(hNM:N=L*M)
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(y:ActualOldOrdinaryOriginalNativeSpin432 M)(c:Fin 3):
    let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m U cut readF a
    let C:=ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*Real.exp (a*(4*m*L)))
    S.positiveRowMass x c≤C ∧ S.positiveColumnMass y c≤C:=by
  let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m U cut readF a
  let F:=ENNReal.ofReal (((L:ℝ)*Real.sqrt L/((L:ℝ)^(4*m)*24))*Real.exp (a*(4*m*L)))
  let G:=fun p:ActualFirstVariablePathChoice L m=>F
  have hCard:Fintype.card (ActualFirstVariablePathChoice L m)=L^(4*m)*24:=by
    simp [ActualFirstVariablePathChoice,ActualFirstVariableOffsetChoice,Fintype.card_fun,Fintype.card_perm,pow_mul,mul_comm,mul_left_comm,mul_assoc]
    rw [←pow_mul,←pow_mul,mul_comm 4 m];norm_num [Nat.factorial]
  have hsum:3*(∑'p:ActualFirstVariablePathChoice L m,G p)=ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*Real.exp (a*(4*m*L))):=by
    simp only [G,tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hCard]
    unfold F
    rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_natCast (L^(4*m)*24),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  constructor
  · rw [←hsum]
    change (∑'y:ActualOldOrdinaryOriginalNativeSpin432 M,∑'e:Fin 3,∑'p:ActualFirstVariablePathChoice L m,S.pricedEntry x y p c e)≤_
    apply actualOldOrdinaryEndpointUniqueMass432 _
      (fun y p=>actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)=
        actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2) G
    · intro y z p hy hz
      apply Prod.ext
      · exact actualOldOrdinaryOriginalSmoothRootInjective432 N M L hL hNM (hy.1.symm.trans hz.1)
      · exact hy.2.symm.trans hz.2
    · intro y p e
      simpa [S,G,F] using actualOldOrdinaryOriginalVariableColumnPathPrice432 N M L m U cut readF a ha hL x y p c e
  · rw [←hsum]
    change (∑'x:ActualOldOrdinaryOriginalNativeSpin432 N,∑'e:Fin 3,∑'p:ActualFirstVariablePathChoice L m,S.pricedEntry x y p e c)≤_
    apply actualOldOrdinaryEndpointUniqueMass432 _
      (fun x p=>actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)=
        actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2) G
    · intro x z p hx hz
      apply Prod.ext
      · funext i
        have he:=congrFun (hx.1.trans hz.1.symm) i
        rw [actualOldOrdinaryOriginalRouteNet432,actualOldOrdinaryOriginalRouteNet432] at he
        exact add_right_cancel he
      · exact hx.2.trans hz.2.symm
    · intro x p e
      simpa [S,G,F] using actualOldOrdinaryOriginalVariableColumnPathPrice432 N M L m U cut readF a ha hL x y p e c
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryEndpointUniqueMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalVariableColumnMass432
