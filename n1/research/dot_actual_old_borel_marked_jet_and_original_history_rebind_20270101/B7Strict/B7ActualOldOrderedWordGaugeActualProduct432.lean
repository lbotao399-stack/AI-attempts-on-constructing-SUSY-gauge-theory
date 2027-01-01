import B7ActualOldOrderedWordGaugeActualPosition432
import B7ActualOldOrderedWordGaugeSelectedColumns432
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Literal original source and pair product expansion under full color G.
Every ordered position is used once, no enlarged observation basis. -/
noncomputable section
namespace B7ActualOldOrderedWordGauge
open scoped Matrix BigOperators

def assignEquiv (N k r:ℕ)(h:k+2*r=N):
    (Fin N→Fin N)≃((Fin k→Fin N)×(Fin r→Fin N×Fin N)) where
  toFun b:=(fun j=>b (positionEquiv N k r h (.inl j)),
    fun j=>(b (positionEquiv N k r h (.inr (j,0))),b (positionEquiv N k r h (.inr (j,1)))))
  invFun u:=fun i=>match (positionEquiv N k r h).symm i with
    | .inl j=>u.1 j
    | .inr (j,t)=>if t=0 then (u.2 j).1 else (u.2 j).2
  left_inv b:=by
    funext i
    obtain ⟨j,rfl⟩:=(positionEquiv N k r h).surjective i
    rcases j with a|⟨j,t⟩
    · simp
    · fin_cases t <;> simp
  right_inv u:=by
    apply Prod.ext
    · funext j
      simp
    · funext j
      simp

def actualPositionWeight (N k r:ℕ)(h:k+2*r=N)
    (A:Matrix (Fin N) (Fin N) ℂ)(f:Fin k→Fin N→ℂ)(b:Fin N→Fin N):ℂ:=
  (∏j:Fin k,f j (b (positionEquiv N k r h (.inl j))))*
  (∏j:Fin r,A (b (positionEquiv N k r h (.inr (j,0))))
    (b (positionEquiv N k r h (.inr (j,1)))))

theorem actualPositionGProduct (N k r:ℕ)(h:k+2*r=N)
    (G:Matrix (Fin N) (Fin N) ℂ)(π:Equiv.Perm (Fin N))(b:Fin N→Fin N):
    (∏i:Fin N,G (π i) (b i))=
    (∏j:Fin k,G (π (positionEquiv N k r h (.inl j))) (b (positionEquiv N k r h (.inl j))))*
    (∏j:Fin r,G (π (positionEquiv N k r h (.inr (j,0)))) (b (positionEquiv N k r h (.inr (j,0))))*
      G (π (positionEquiv N k r h (.inr (j,1)))) (b (positionEquiv N k r h (.inr (j,1))))) :=by
  rw [←Equiv.prod_comp (positionEquiv N k r h)]
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,Fin.prod_univ_two]

theorem transformedPairEntry (N:ℕ)(G A:Matrix (Fin N) (Fin N) ℂ)(i j:Fin N):
    (G*A*Gᵀ) i j=∑ab:Fin N×Fin N,G i ab.1*G j ab.2*A ab.1 ab.2:=by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem actualPositionWeight_expand (N k r:ℕ)(h:k+2*r=N)
    (G A:Matrix (Fin N) (Fin N) ℂ)(f:Fin k→Fin N→ℂ)(π:Equiv.Perm (Fin N)):
    actualPositionWeight N k r h (G*A*Gᵀ) (fun j=>G*ᵥ f j) π=
      ∑b:Fin N→Fin N,(∏i:Fin N,G (π i) (b i))*actualPositionWeight N k r h A f b:=by
  classical
  let e:=positionEquiv N k r h
  let S:=fun (j:Fin k)(a:Fin N)=>G (π (e (.inl j))) a*f j a
  let P:=fun (j:Fin r)(ab:Fin N×Fin N)=>
    G (π (e (.inr (j,0)))) ab.1*G (π (e (.inr (j,1)))) ab.2*A ab.1 ab.2
  change (∏j:Fin k,∑a:Fin N,S j a)*
    (∏j:Fin r,(G*A*Gᵀ) (π (e (.inr (j,0)))) (π (e (.inr (j,1)))))=_
  simp_rw [transformedPairEntry]
  change (∏j:Fin k,∑a,S j a)*(∏j:Fin r,∑ab,P j ab)=_
  rw [Fintype.prod_sum,Fintype.prod_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    (∑a:Fin k→Fin N,∑p:Fin r→Fin N×Fin N,(∏j:Fin k,S j (a j))*(∏j:Fin r,P j (p j))) =
      ∑u:(Fin k→Fin N)×(Fin r→Fin N×Fin N),(∏j:Fin k,S j (u.1 j))*(∏j:Fin r,P j (u.2 j)) :=
        (Fintype.sum_prod_type (fun u:(Fin k→Fin N)×(Fin r→Fin N×Fin N)=>
          (∏j:Fin k,S j (u.1 j))*(∏j:Fin r,P j (u.2 j)))).symm
    _ = _ := by
      apply Fintype.sum_equiv (assignEquiv N k r h).symm
      intro u
      let b:Fin N→Fin N:=(assignEquiv N k r h).symm u
      change (∏j:Fin k,S j (u.1 j))*(∏j:Fin r,P j (u.2 j))=
        (∏i:Fin N,G (π i) (b i))*actualPositionWeight N k r h A f b
      have hb:(assignEquiv N k r h) b=u:=(assignEquiv N k r h).apply_symm_apply u
      have ho (j:Fin k):b (e (.inl j))=u.1 j:=
        congrArg (fun v=>v.1 j) hb
      have hp0 (j:Fin r):b (e (.inr (j,0)))=(u.2 j).1:=
        congrArg (fun v=>(v.2 j).1) hb
      have hp1 (j:Fin r):b (e (.inr (j,1)))=(u.2 j).2:=
        congrArg (fun v=>(v.2 j).2) hb
      rw [actualPositionGProduct N k r h]
      change (∏j:Fin k,S j (u.1 j))*(∏j:Fin r,P j (u.2 j))=
        ((∏j:Fin k,G (π (e (.inl j))) (b (e (.inl j))))*
         (∏j:Fin r,G (π (e (.inr (j,0)))) (b (e (.inr (j,0))))*
          G (π (e (.inr (j,1)))) (b (e (.inr (j,1))))))*
        ((∏j:Fin k,f j (b (e (.inl j))))*
          (∏j:Fin r,A (b (e (.inr (j,0)))) (b (e (.inr (j,1))))))
      simp only [ho,hp0,hp1,S,P,Finset.prod_mul_distrib]
      ring

end B7ActualOldOrderedWordGauge
#print axioms B7ActualOldOrderedWordGauge.actualPositionWeight_expand
