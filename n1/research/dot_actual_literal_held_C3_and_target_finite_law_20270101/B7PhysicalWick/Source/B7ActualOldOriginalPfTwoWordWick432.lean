import B7ActualOldOriginalPfFirstPairSource432

/-! Exact two-linear-field insertion in the literal original oriented
orderedWord. Positive exponent convention gives g^T A^-1 f. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators

theorem actual_pf_rankTwo_derivative_inverse (r:ℕ)(A:OMat ((r+1)*2))(hs:Aᵀ= -A)(hu:IsUnit A)
    (f g:Fin ((r+1)*2)→ℂ):
    HasDerivAt (fun t:ℂ=>pfaffianOrdered ((r+1)*2) (A+t • rankTwoSource f g))
      ((g⬝ᵥ(A⁻¹*ᵥf))*pfaffianOrdered ((r+1)*2) A) 0:=by
  have he:(fun t:ℂ=>pfaffianOrdered ((r+1)*2) (A+t • rankTwoSource f g))=
      (fun t:ℂ=>(1+t*(g⬝ᵥ(A⁻¹*ᵥf)))*pfaffianOrdered ((r+1)*2) A):=by
    funext t
    exact actual_pf_rankTwo_source_exact (by exact even_two.mul_left _) A hs hu f g t
  rw [he]
  have hlin:HasDerivAt (fun t:ℂ=>t*(g⬝ᵥ(A⁻¹*ᵥf))) (g⬝ᵥ(A⁻¹*ᵥf)) (0:ℂ):=hasDerivAt_mul_const _
  exact (hlin.const_add 1).mul_const _

theorem actual_ordered_two_inverse (r:ℕ)(A:OMat ((r+1)*2))(hs:Aᵀ= -A)(hu:IsUnit A)
    (f g:Fin ((r+1)*2)→ℂ):
    orderedWord ((r+1)*2) 2 A ![f,g]=(g⬝ᵥ(A⁻¹*ᵥf))*pfaffianOrdered ((r+1)*2) A:=by
  have d1:=actual_pf_derivative_pairs (r+1) A (rankTwoSource f g)
  have d2:=actual_pf_rankTwo_derivative_inverse r A hs hu f g
  have hd:=d1.unique d2
  rw [actual_marked_pair_factor,actual_firstPair_rankTwo_sum] at hd
  rw [actual_ordered_two_firstPair]
  let S:=∑π:Equiv.Perm (Fin ((r+1)*2)),firstPairSourceTerm r A f g π
  change ((2:ℂ)^(r+1)*(Nat.factorial (r+1):ℂ))⁻¹*(((r+1:ℕ):ℂ)*(2*S))=_ at hd
  change S/((2:ℂ)^r*(Nat.factorial r:ℂ))=_
  have he:((2:ℂ)^(r+1)*(Nat.factorial (r+1):ℂ))⁻¹*(((r+1:ℕ):ℂ)*(2*S))=S/((2:ℂ)^r*(Nat.factorial r:ℂ)):=by
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
    have hr:((r+1:ℕ):ℂ)≠0:=by exact_mod_cast (Nat.succ_ne_zero r)
    have hf:(Nat.factorial r:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero r
    have hp:(2:ℂ)^r≠0:=pow_ne_zero _ (by norm_num)
    field_simp [hr,hf,hp]
  exact he.symm.trans hd

theorem actual_ordered_two_inverse_even (N:ℕ)(hN:Even N)(hpos:0<N)
    (A:OMat N)(hs:Aᵀ= -A)(hu:IsUnit A)(f g:Fin N→ℂ):
    orderedWord N 2 A ![f,g]=(g⬝ᵥ(A⁻¹*ᵥf))*pfaffianOrdered N A:=by
  obtain ⟨k,hk⟩:=hN
  have hkpos:0<k:=by omega
  obtain ⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  have hN':N=(r+1)*2:=by omega
  cases hN'
  exact actual_ordered_two_inverse r A hs hu f g
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_ordered_two_inverse
#print axioms B7ActualOldOriginalObsGauge.actual_ordered_two_inverse_even
