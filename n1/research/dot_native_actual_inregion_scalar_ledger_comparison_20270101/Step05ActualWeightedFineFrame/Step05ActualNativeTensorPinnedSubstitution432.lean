import Step05ActualNativeTensorSubstitution432

/-! Pinned numbered external leg tensor bound under the same
physical linear substitution. All other slots cost row B, the
fixed external leg costs column B, so the exact price is B^k
without the number of physical roots. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {X R I J:Type}[PseudoMetricSpace X][Fintype R][Fintype I][Fintype J][DecidableEq I][DecidableEq J]
variable {k:ℕ}

def rawTopNativePinnedTensorMass432(r0:R→X)(i0:I→X)(ρ:ℝ)(T:R→(Fin k→I)→ℝ)(s:Fin k)(x:I):ℝ:=
  ∑r:R,∑i:(Fin k→I),if i s=x then rawTopNativeTensorRootWeight432 r0 i0 ρ T r i else 0

theorem rawTopNativePinnedProductSum432 (s:Fin k)(x:J)(w:Fin k→J→ℝ)(B:ℝ)(hB:0≤B)
    (hw0:∀t y,0≤w t y)(hw:∀t,∑y:J,w t y≤B):
    (∑j:(Fin k→J),if j s=x then (∏t:Fin k,w t (j t)) else 0)≤
      w s x*B^(k-1):=by
  classical
  let u:=fun (t:Fin k)(y:J)=>if t=s then (if y=x then w t y else 0) else w t y
  have hprod(j:Fin k→J):(if j s=x then ∏t:Fin k,w t (j t) else 0)=∏t:Fin k,u t (j t):=by
    by_cases hx:j s=x
    · rw [if_pos hx]
      apply Finset.prod_congr rfl
      intro t _
      by_cases ht:t=s
      · subst t;simp [u,hx]
      · simp [u,ht]
    · rw [if_neg hx]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      simp [u,hx]
  simp_rw [hprod,←Fintype.prod_sum]
  have hs:∑y:J,u s y=w s x:=by simp [u]
  calc
    _=(∏t∈(Finset.univ:Finset (Fin k)).erase s,∑y:J,u t y)*w s x:=by
      rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ s),hs]
    _≤(∏t∈(Finset.univ:Finset (Fin k)).erase s,B)*w s x:=by
      apply mul_le_mul_of_nonneg_right _ (hw0 s x)
      exact Finset.prod_le_prod
        (fun t ht=>by
          have hts:t≠s:=(Finset.mem_erase.mp ht).1
          simpa [u,hts] using Finset.sum_nonneg (fun y _=>hw0 t y))
        (fun t ht=>by
          have hts:t≠s:=(Finset.mem_erase.mp ht).1
          simpa [u,hts] using hw t)
    _=_:=by simp [Finset.card_erase_of_mem (Finset.mem_univ s),mul_comm]

theorem rawTopNativeTensorSubstPinnedCap432(r0:R→X)(i0:I→X)(j0:J→X)
    (ρ:ℝ)(hρ:0≤ρ)(T:R→(Fin k→I)→ℝ)(A:Matrix I J ℝ)(B C:ℝ)(hB:0≤B)(hC:0≤C)
    (s:Fin k)(hT:∀x:I,rawTopNativePinnedTensorMass432 r0 i0 ρ T s x≤C)
    (hA:rawTopNativeRectCap432 i0 j0 ρ A B)(x:J):
    rawTopNativePinnedTensorMass432 r0 j0 ρ (rawTopNativeTensorSubst432 T A) s x≤C*B^k:=by
  classical
  let W:=rawTopNativeRectWeight432 i0 j0 ρ A
  let V:=rawTopNativeTensorRootWeight432 r0 i0 ρ T
  let D:=B^(k-1)
  have hW(i:I)(j:J):0≤W i j:=by unfold W rawTopNativeRectWeight432;positivity
  have hV(r:R)(i:Fin k→I):0≤V r i:=by unfold V rawTopNativeTensorRootWeight432;positivity
  have hD:0≤D:=pow_nonneg hB _
  unfold rawTopNativePinnedTensorMass432
  calc
    _≤∑r:R,∑j:(Fin k→J),∑i:(Fin k→I),V r i*(if j s=x then ∏t:Fin k,W (i t) (j t) else 0):=by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro j _
      by_cases hj:j s=x
      · simpa only [if_pos hj] using rawTopNativeTensorSubstPointwise432 r0 i0 j0 ρ hρ T A r j
      · simp [hj]
    _=∑r:R,∑i:(Fin k→I),V r i*(∑j:(Fin k→J),if j s=x then ∏t:Fin k,W (i t) (j t) else 0):=by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum]
    _≤∑r:R,∑i:(Fin k→I),V r i*(W (i s) x*D):=by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left
        (rawTopNativePinnedProductSum432 s x (fun t j=>W (i t) j) B hB (fun _ _=>hW _ _) (fun t=>hA.2.1 (i t))) (hV r i))
    _=(∑y:I,W y x*rawTopNativePinnedTensorMass432 r0 i0 ρ T s y)*D:=by
      let H:=fun (r:R)(i:Fin k→I)(y:I)=>W y x*((if i s=y then V r i else 0)*D)
      have hsum(r:R)(i:Fin k→I):V r i*(W (i s) x*D)=∑y:I,H r i y:=by
        rw [Finset.sum_eq_single (i s)]
        · simp [H];ring
        · intro y _ hy;simp [H,Ne.symm hy]
        · simp
      simp_rw [hsum]
      let E:R×((Fin k→I)×I)≃I×(R×(Fin k→I)):={
        toFun p:=(p.2.2,p.1,p.2.1)
        invFun p:=(p.2.1,p.2.2,p.1)
        left_inv p:=by rcases p with ⟨r,i,y⟩;rfl
        right_inv p:=by rcases p with ⟨y,r,i⟩;rfl}
      have hreorder:(∑r:R,∑i:(Fin k→I),∑y:I,H r i y)=∑y:I,∑r:R,∑i:(Fin k→I),H r i y:=by
        simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv E
          (fun p:R×((Fin k→I)×I)=>H p.1 p.2.1 p.2.2)
          (fun p:I×(R×(Fin k→I))=>H p.2.1 p.2.2 p.1) (fun _=>rfl)
      rw [hreorder]
      unfold H rawTopNativePinnedTensorMass432
      simp_rw [←mul_assoc,←Finset.sum_mul,←Finset.mul_sum]
      rfl
    _≤(∑y:I,W y x*C)*D:=by
      apply mul_le_mul_of_nonneg_right _ hD
      exact Finset.sum_le_sum fun y _=>mul_le_mul_of_nonneg_left (hT y) (hW y x)
    _≤(B*C)*D:=by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA.2.2 x) hC) hD
    _=C*B^k:=by
      have hk:0<k:=Nat.zero_lt_of_lt s.isLt
      unfold D
      calc
        _=C*(B^(k-1)*B):=by ring
        _=_:=by rw [←pow_succ,show k-1+1=k by omega]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePinnedProductSum432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorSubstPinnedCap432
