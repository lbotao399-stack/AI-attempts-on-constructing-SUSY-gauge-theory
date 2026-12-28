import XuGap.NativeSmoothBandPrincipal947
namespace XuGap.NativeSmoothBandNonprincipal947
noncomputable section
open scoped BigOperators
open Real Finset XuGap.NativeSmoothBandPrincipal947 XuGap.NativeSmoothBandRegular947 XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAliasSum947 XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeOverlapGradientSymbol947

def analyticAliasTerm (k:ℕ) (p:Momentum) (r:Alias) (i:Fin 4):ℝ :=
  let q:=aliasArg (2*k+1) p r
  (width k)⁻¹*(analyticBoxProduct k q)^8*(Real.sin (q i)/(wilsonOmega q+wilsonW q))

def nonprincipalVector (k:ℕ) (p:Momentum):Momentum :=
  fun i=>∑ r∈(centeredAliases k).erase 0,analyticAliasTerm k p r i

theorem analyticAliasTerm_eq (k:ℕ) (p:Momentum) (r:Alias) (hr:r∈centeredAliases k)
    (hp:∀ i,|p i|≤Real.pi) (i:Fin 4) :
    analyticAliasTerm k p r i=graphTerm (2*k+1) p r i:=by
  unfold analyticAliasTerm graphTerm width
  dsimp only
  rw [analyticBoxProduct_eq k _ (centeredAliases_arg k p hp r hr)]

theorem nonprincipal_denom_pos (k:ℕ) (r:Alias) (hr:r∈(centeredAliases k).erase 0):
    0<wilsonOmega (aliasArg (2*k+1) 0 r)+wilsonW (aliasArg (2*k+1) 0 r):=by
  have hp (i:Fin 4):|(0:Momentum) i|≤Real.pi:=by simp [Real.pi_pos.le]
  have h:=aliasArg_norm_nonprincipal (2*k+1) (by omega) 0 hp r (Finset.ne_of_mem_erase hr)
  have hn:‖aliasArg (2*k+1) 0 r‖≠0:=ne_of_gt (lt_of_lt_of_le (by positivity : 0<Real.pi/((2*k+1:ℕ):ℝ)) h)
  exact centered_denom_positive _ (centeredAliases_arg k 0 hp r (Finset.mem_of_mem_erase hr)) hn

theorem analyticAliasTerm_contDiffAt (k:ℕ) (r:Alias) (hr:r∈(centeredAliases k).erase 0)
    (i:Fin 4) (n:ℕ∞):ContDiffAt ℝ n (fun p:Momentum=>analyticAliasTerm k p r i) 0:=by
  have ha:=aliasArg_contDiff (2*k+1) r n
  have hb:=((analyticBoxProduct_contDiff k n).comp ha).pow 8
  have hs:=Real.contDiff_sin.comp (aliasArg_component_contDiff (2*k+1) r i n)
  have hd:=((wilsonOmega_contDiff n).add (wilsonW_contDiff n)).comp ha
  exact (contDiffAt_const.mul hb.contDiffAt).mul
    (hs.contDiffAt.div hd.contDiffAt (nonprincipal_denom_pos k r hr).ne')

theorem nonprincipalVector_contDiffAt (k:ℕ) (n:ℕ∞):ContDiffAt ℝ n (nonprincipalVector k) 0:=by
  rw [contDiffAt_pi]
  intro i
  unfold nonprincipalVector
  exact ContDiffAt.sum (fun r hr=>analyticAliasTerm_contDiffAt k r hr i n)

theorem principal_graphTerm (k:ℕ) (p:Momentum) (hp:∀ i,|p i|≤Real.pi) (i:Fin 4):
    graphTerm (2*k+1) p 0 i=principalAmp k p*scaledSine k p i/principalDen k p:=by
  unfold principalAmp scaledSine principalDen graphTerm principalQ
  rw [analyticBoxProduct_eq k _ (centeredAliases_arg k p hp 0 (centeredAliases_zero k))]
  have hM:width k≠0:=(width_pos k).ne'
  change (width k)⁻¹*boxProduct (2*k+1) (aliasArg (2*k+1) p 0)^8*
    (Real.sin (aliasArg (2*k+1) p 0 i)/(wilsonOmega (aliasArg (2*k+1) p 0)+wilsonW (aliasArg (2*k+1) p 0)))=_
  by_cases hden:wilsonOmega (aliasArg (2*k+1) p 0)+wilsonW (aliasArg (2*k+1) p 0)=0
  · simp [hden]
  · field_simp [hM,hden]
    ring

def regularVector (k:ℕ) (p:Momentum):Momentum :=
  principalAmp k p • scaledSine k p + principalDen k p • nonprincipalVector k p

theorem graphVector_split (k:ℕ) (p:Momentum) (hp:∀ i,|p i|≤Real.pi) (hz:p≠0) :
    smoothBandWidth k p=(principalDen k p)⁻¹ • regularVector k p := by
  funext i
  unfold smoothBandWidth smoothGraphVector
  rw [←Finset.sum_erase_add _ _ (centeredAliases_zero k),principal_graphTerm k p hp]
  have hsum :
      (∑ r∈(centeredAliases k).erase 0,graphTerm (2*k+1) p r i)=nonprincipalVector k p i := by
    unfold nonprincipalVector
    apply Finset.sum_congr rfl
    intro r hr
    symm
    exact analyticAliasTerm_eq k p r (Finset.mem_of_mem_erase hr) hp i
  rw [hsum]
  unfold regularVector
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  have hD:principalDen k p≠0:=(principalDen_positive k p hp hz).ne'
  field_simp [hD]
  ring

theorem regularVector_zero (k:ℕ):regularVector k 0=0:=by
  rw [regularVector,principalAmp_value,principalDen_value,scaledSine_value,smul_zero,zero_smul,add_zero]

theorem regularVector_deriv (k:ℕ):HasFDerivAt (regularVector k) (ContinuousLinearMap.id ℝ Momentum) 0:=by
  have hA:=((principalAmp_contDiff k 1).differentiable (by norm_num) 0).hasFDerivAt
  have hd:=scaledSine_deriv k
  have hD:=principalDen_deriv k
  have hu:=((nonprincipalVector_contDiffAt k 1).differentiableAt (by norm_num)).hasFDerivAt
  have hh:=(hA.smul hd).add (hD.smul hu)
  convert hh using 1
  ext p i
  simp [regularVector,principalAmp_value,scaledSine_value,principalDen_value]

end
end XuGap.NativeSmoothBandNonprincipal947
#print axioms XuGap.NativeSmoothBandNonprincipal947.analyticAliasTerm_eq
#print axioms XuGap.NativeSmoothBandNonprincipal947.nonprincipal_denom_pos
#print axioms XuGap.NativeSmoothBandNonprincipal947.analyticAliasTerm_contDiffAt
#print axioms XuGap.NativeSmoothBandNonprincipal947.nonprincipalVector_contDiffAt
#print axioms XuGap.NativeSmoothBandNonprincipal947.principal_graphTerm
#print axioms XuGap.NativeSmoothBandNonprincipal947.graphVector_split
#print axioms XuGap.NativeSmoothBandNonprincipal947.regularVector_zero
#print axioms XuGap.NativeSmoothBandNonprincipal947.regularVector_deriv
