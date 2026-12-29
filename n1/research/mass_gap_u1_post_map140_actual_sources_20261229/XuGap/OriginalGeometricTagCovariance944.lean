import XuGap.OriginalGeometricTagSwap944

/-! Exact signed two-copy covariance on the original finite independent
geometric-reference roster, in a commutative coefficient ring. The
extra copy is only used in the proof of the covariance, not the
physical predictor's actual retained tag/seed law. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable {n:ℕ} {A R:Type*} [Fintype A] [CommRing R]

theorem originalGeomSwapIncrement944 (w:Fin n→A→R) (F G:(Fin n→A)→R) (v:Fin n):
    2*(∑ p:OriginalGeomPair944 n A,originalGeomPairWeight944 w p*F p.1*
      (G (originalGeomHybrid944 v.val p)-G (originalGeomHybrid944 (v.val+1) p))) =
    ∑ p:OriginalGeomPair944 n A,originalGeomPairWeight944 w p*
      (F p.1-F (originalGeomSwap944 v p).1)*
      (G (originalGeomHybrid944 v.val p)-G (originalGeomHybrid944 (v.val+1) p)):=by
  classical
  let W:=originalGeomPairWeight944 w
  let D:OriginalGeomPair944 n A → R:=fun p=>G (originalGeomHybrid944 v.val p)-G (originalGeomHybrid944 (v.val+1) p)
  have hW:∀ p,W (originalGeomSwap944 v p)=W p:=originalGeomPairWeightSwap944 w v
  have hD:∀ p,D (originalGeomSwap944 v p)= -D p:=by
    intro p; unfold D
    rw [originalGeomHybridSwapBefore944,originalGeomHybridSwapAfter944]; ring
  have hS:(∑ p:OriginalGeomPair944 n A,W p*F p.1*D p)=
      ∑ p:OriginalGeomPair944 n A,W p*F (originalGeomSwap944 v p).1*(-D p):=by
    apply Fintype.sum_equiv (originalGeomSwapEquiv944 v)
    intro p
    change W p*F p.1*D p = W (originalGeomSwap944 v p)*
      F (originalGeomSwap944 v (originalGeomSwap944 v p)).1*(-D (originalGeomSwap944 v p))
    rw [hW,hD,neg_neg]
    have he:(originalGeomSwap944 v (originalGeomSwap944 v p))=p:=(originalGeomSwapEquiv944 v).left_inv p
    rw [he]
  change 2*(∑ p:OriginalGeomPair944 n A,W p*F p.1*D p)=
    ∑ p:OriginalGeomPair944 n A,W p*(F p.1-F (originalGeomSwap944 v p).1)*D p
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
  simp only [mul_neg,Finset.sum_neg_distrib] at hS
  rw [←neg_eq_iff_eq_neg] at hS
  rw [←hS]
  ring

omit [Fintype A] in
theorem originalGeomAdjacentSum944 (H:ℕ→R) (n:ℕ):
    (∑ i:Fin n,(H i.val-H (i.val+1)))=H 0-H n:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp [ih]

omit [Fintype A] [CommRing R] in
theorem originalGeomHybridEnds944 (p:OriginalGeomPair944 n A):
    originalGeomHybrid944 0 p=p.1 ∧ originalGeomHybrid944 n p=p.2:=by
  constructor
  · funext i; simp [originalGeomHybrid944]
  · funext i; simp [originalGeomHybrid944,i.isLt]

theorem originalGeomPairTelescoping944 (w:Fin n→A→R) (F G:(Fin n→A)→R):
    2*(∑ p:OriginalGeomPair944 n A,originalGeomPairWeight944 w p*F p.1*(G p.1-G p.2))=
    ∑ v:Fin n, ∑ p:OriginalGeomPair944 n A,originalGeomPairWeight944 w p*
      (F p.1-F (originalGeomSwap944 v p).1)*
      (G (originalGeomHybrid944 v.val p)-G (originalGeomHybrid944 (v.val+1) p)):=by
  classical
  simp_rw [← originalGeomSwapIncrement944 w F G]
  rw [←Finset.mul_sum,Finset.sum_comm]
  apply congrArg (fun x:R=>2*x)
  apply Finset.sum_congr rfl
  intro p hp
  rw [←Finset.mul_sum,originalGeomAdjacentSum944 (fun k=>G (originalGeomHybrid944 k p)) n]
  rw [(originalGeomHybridEnds944 p).1,(originalGeomHybridEnds944 p).2]

theorem originalGeomWeightMass944 (w:Fin n→A→R) (hw:∀ i,∑ a,w i a=1):
    (∑ θ:Fin n→A,originalGeomWeight944 w θ)=1:=by
  classical
  unfold originalGeomWeight944
  rw [←Fintype.prod_sum]
  simp_rw [hw,Finset.prod_const_one]

theorem originalGeomCovariance944 (w:Fin n→A→R) (hw:∀ i,∑ a,w i a=1) (F G:(Fin n→A)→R):
    2*((∑ θ:Fin n→A,originalGeomWeight944 w θ*F θ*G θ)-
      (∑ θ:Fin n→A,originalGeomWeight944 w θ*F θ)*(∑ θ:Fin n→A,originalGeomWeight944 w θ*G θ))=
    ∑ v:Fin n, ∑ p:OriginalGeomPair944 n A,originalGeomPairWeight944 w p*
      (F p.1-F (originalGeomSwap944 v p).1)*
      (G (originalGeomHybrid944 v.val p)-G (originalGeomHybrid944 (v.val+1) p)):=by
  classical
  rw [←originalGeomPairTelescoping944]
  apply congrArg (fun x:R=>2*x)
  let W:=originalGeomWeight944 w
  change _ = ∑ p:OriginalGeomPair944 n A,W p.1*W p.2*F p.1*(G p.1-G p.2)
  rw [Fintype.sum_prod_type]
  simp only [mul_sub,Finset.sum_sub_distrib]
  have h1:∀ θ:Fin n→A,(∑ φ:Fin n→A,W θ*W φ*F θ*G θ)=W θ*F θ*G θ:=by
    intro θ
    calc
      _=∑ φ:Fin n→A,(W θ*F θ*G θ)*W φ:=by apply Finset.sum_congr rfl; intros; ring
      _=(W θ*F θ*G θ)*(∑ φ:Fin n→A,W φ):=by rw [Finset.mul_sum]
      _=W θ*F θ*G θ:=by rw [originalGeomWeightMass944 w hw]; ring
  have h2:∀ θ:Fin n→A,(∑ φ:Fin n→A,W θ*W φ*F θ*G φ)=(W θ*F θ)*(∑ φ:Fin n→A,W φ*G φ):=by
    intro θ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  simp_rw [h1,h2]
  rw [←Finset.sum_mul]

#print axioms originalGeomSwapIncrement944
#print axioms originalGeomAdjacentSum944
#print axioms originalGeomPairTelescoping944
#print axioms originalGeomWeightMass944
#print axioms originalGeomCovariance944
end
end XuGap
