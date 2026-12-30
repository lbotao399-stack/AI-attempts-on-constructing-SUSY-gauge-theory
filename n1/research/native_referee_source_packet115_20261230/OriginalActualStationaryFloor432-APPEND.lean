
namespace OriginalActualFlatGraph
open scoped BigOperators
open Real
noncomputable section

def principalFilterFloor (m:ℕ):ℝ:=(2/Real.pi)^(4*m)*Real.exp (-4*(m+1:ℝ))
theorem principalFilterFloor_pos (m:ℕ):0<principalFilterFloor m:=by
  unfold principalFilterFloor
  positivity

theorem actualPrincipalMomentum_sq (ratio:ℕ→ℕ)(s N:ℕ)(p:Momentum):
    vSq (principalMomentum ratio s N p)=vSq p/(historyWidth ratio s N:ℝ)^2:=by
  unfold vSq principalMomentum
  simp_rw [div_pow]
  rw [Finset.sum_div]

theorem actualPrincipalScaledBare_lower (ratio:ℕ→ℕ)(hr:∀ j,3≤ratio j)
    (s N:ℕ)(hs:s<N)(p:Momentum)(hp:∀ μ,|p μ|≤Real.pi)(hQ:0<vSq p):
    1/Real.pi^4 ≤ ((historyWidth ratio s N:ℝ)⁻¹)^2*
      vSq (bareMomentumVector (principalMomentum ratio s N p)):=by
  let M:=historyWidth ratio s N
  have hm:3≤M:=by
    have h:=actualWidth_ge_three_power ratio hr s N
    have hk:1≤N-s:=by omega
    exact le_trans (show 3≤3^(N-s) by
      simpa using pow_le_pow_right' (by decide : (1:ℕ)≤3) hk) h
  have hmR:(3:ℝ)≤M:=by exact_mod_cast hm
  have hM:0<(M:ℝ):=by linarith
  have hq (μ:Fin 4):|principalMomentum ratio s N p μ|≤Real.pi/2:=by
    unfold principalMomentum
    change |p μ/(M:ℝ)|≤_
    rw [abs_div,abs_of_pos hM]
    apply (div_le_iff₀ hM).2
    exact (hp μ).trans (by nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (show (0:ℝ)≤M-2 by linarith)])
  have hqQ:0<vSq (principalMomentum ratio s N p):=by
    rw [actualPrincipalMomentum_sq]
    exact div_pos hQ (by positivity)
  have hb:=actualBareVector_lower (principalMomentum ratio s N p) hq hqQ
  have hread:vSq (principalMomentum ratio s N p)=vSq p/(M:ℝ)^2:=
    actualPrincipalMomentum_sq ratio s N p
  have hbound:vSq p≤4*Real.pi^2:=by
    unfold vSq
    calc
      _≤∑ μ:Fin 4,Real.pi^2:=by
        apply Finset.sum_le_sum
        intro μ _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp μ) 2
      _=_:=by simp
  calc
    _=(2/Real.pi)^2/(4*Real.pi^2):=by field_simp [Real.pi_pos.ne'];norm_num
    _≤(2/Real.pi)^2/vSq p:=div_le_div_of_nonneg_left (by positivity) hQ hbound
    _=((M:ℝ)⁻¹)^2*((2/Real.pi)^2/vSq (principalMomentum ratio s N p)):=by
      rw [hread]
      field_simp
    _≤_:=mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem actualPrincipalA_floor (ratio order:ℕ→ℕ)(hr:∀ j,3≤ratio j)
    (s N:ℕ)(hs:s<N)(p:Momentum)(hp:∀ μ,|p μ|≤Real.pi)(hQ:0<vSq p)
    (hg:∀ j,order j≤order s+(j-s)):
    (principalFilterFloor (order s))^2/Real.pi^4≤actualHistoryA ratio order s N p:=by
  let M:=historyWidth ratio s N
  have hM:0<M:=historyWidth_pos ratio s N (fun j=>by have:=hr j;omega)
  let l0:Fin 4→Fin M:=fun _=>⟨0,hM⟩
  have hq:aliasMomentum M p l0=principalMomentum ratio s N p:=by
    funext μ
    simp [aliasMomentum,principalMomentum,l0,M]
  let H:=historyFilter ratio order s N (principalMomentum ratio s N p)
  let V:=vSq (bareMomentumVector (principalMomentum ratio s N p))
  have hH:principalFilterFloor (order s)≤H:=
    actualPrincipalHistoryFilter_lower ratio order hr s N hs p hp hg
  have hb:1/Real.pi^4≤((M:ℝ)⁻¹)^2*V:=
    actualPrincipalScaledBare_lower ratio hr s N hs p hp hQ
  have hV:0≤V:=by dsimp [V,vSq]; positivity
  unfold actualHistoryA
  change _≤((M:ℝ)⁻¹)^2*∑ l:Fin 4→Fin M,
    historyFilter ratio order s N (aliasMomentum M p l)^2*
      vSq (bareMomentumVector (aliasMomentum M p l))
  calc
    _=(principalFilterFloor (order s))^2*(1/Real.pi^4):=by ring
    _≤H^2*(((M:ℝ)⁻¹)^2*V):=
      mul_le_mul (pow_le_pow_left₀ (principalFilterFloor_pos _).le hH 2)
        hb (by positivity) (sq_nonneg _)
    _=((M:ℝ)⁻¹)^2*(H^2*V):=by ring
    _≤_ :=by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h:=Finset.single_le_sum
        (f:=fun l:Fin 4→Fin M=>historyFilter ratio order s N (aliasMomentum M p l)^2*
          vSq (bareMomentumVector (aliasMomentum M p l)))
        (fun l _=>by unfold vSq;positivity) (Finset.mem_univ l0)
      rw [hq] at h
      exact h

theorem actualStationaryMetric_uniform_floor (ratio order:ℕ→ℕ)(N:ℕ)
    (hr:∀ j,3≤ratio j)(ho:∀ j,Odd (ratio j))(hord:∀ j,0<order j)
    (k:ℕ)(hk:0<k)(hkn:k≤N)(p:Momentum)
    (hp:∀ μ,|p μ|≤Real.pi)(hQ:0<vSq p)
    (hg:∀ j,order j≤order (N-k)+(j-(N-k))):
    let b:ℝ:=(principalFilterFloor (order (N-k)))^2/Real.pi^4
    b/(1+b)≤actualHistoryWeight ratio order N k p:=by
  dsimp only
  let b:ℝ:=(principalFilterFloor (order (N-k)))^2/Real.pi^4
  let A:=actualHistoryA ratio order (N-k) N p
  have hb:0<b:=div_pos (sq_pos_of_pos (principalFilterFloor_pos _)) (by positivity)
  have hA:b≤A:=actualPrincipalA_floor ratio order hr (N-k) N (by omega) p hp hQ hg
  have hpos:0<A:=lt_of_lt_of_le hb hA
  calc
    _=b/(1+b):=rfl
    _≤A/(1+A):=(div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith)
    _≤_:=actualHistoryWeight_generated_lower ratio order N
      (fun j=>by have:=hr j;omega) ho hord k hkn p

end
end OriginalActualFlatGraph
#print axioms OriginalActualFlatGraph.principalFilterFloor_pos
#print axioms OriginalActualFlatGraph.actualPrincipalMomentum_sq
#print axioms OriginalActualFlatGraph.actualPrincipalScaledBare_lower
#print axioms OriginalActualFlatGraph.actualPrincipalA_floor
#print axioms OriginalActualFlatGraph.actualStationaryMetric_uniform_floor
