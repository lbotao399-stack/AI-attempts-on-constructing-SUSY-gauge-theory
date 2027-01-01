import ActualOldOrdinarySpinFilterUniform432
import ActualOldOrdinaryWilsonNonprincipalAliasKernel432
import ActualHistoryAliasWeightMass432
/-! Actual variable spin nonprincipal u sum from literal history
filter and genuine microscopic alias cone, before finer depth.
No arbitrary nonprincipal remainder bank. The principal pole
and regular projection are separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasNonprincipalAxis432(L:ℕ)(hL:0<L)(l:HistAlias L)
    (h:l≠histPrincipalAlias L hL):∃i:Fin 4,actualHistAliasRealOffset432 L l i≠0:=by
  by_contra h0
  push_neg at h0
  apply h
  funext i;apply Fin.ext
  have hc:=h0 i
  unfold actualHistAliasRealOffset432 actualHistAliasOffset432 at hc
  have he:((l i).val:ℤ)-(((L-1)/2:ℕ):ℤ)=0:=by exact_mod_cast hc
  change (l i).val=(L-1)/2
  omega

theorem actualOldOrdinarySpinNonprincipalUniform432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (hA:ActualOldOrdinarySpinAdmitted432 (s::tail))(hm:1≤s.J-1)
    (p:HistMomentum)(i:Fin 4)(η:ℝ)(hη:0≤η)(hη1:4*η≤1)
    (hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η):
    let C:=Real.exp (4*η)*(Real.exp η*actualHistAliasLineConstant432 η)^(4*(s.J-1))
    ‖actualOldOrdinarySpinNonprincipalLiteral432 (s::tail) p i‖≤
      C^2*(32/(actualOldOrdinaryWilsonConeC432*Real.pi))*
        (∑' z:ℤ,actualHistIntegerWeight432 z)^4:=by
  classical
  dsimp
  let M:=actualOldOrdinarySpinWidthLiteral432 (s::tail)
  let C:=Real.exp (4*η)*(Real.exp η*actualHistAliasLineConstant432 η)^(4*(s.J-1))
  let K:=32/(actualOldOrdinaryWilsonConeC432*Real.pi)
  have hK:0≤K:=by dsimp [K,actualOldOrdinaryWilsonConeC432];positivity
  have hC:0≤C:=by dsimp [C,actualHistAliasLineConstant432];positivity
  have hM:0<M:=actualOldOrdinarySpinWidthPos432 (s::tail)
  have hMr:0<(M:ℝ):=by exact_mod_cast hM
  have hO:M%2=1:=by
    dsimp [M]
    rw [←actualOldOrdinarySpinRosterWidth432 (s::tail)]
    exact (actualOldOrdinarySpinRosterExact432 (s::tail) hA).1
  unfold actualOldOrdinarySpinNonprincipalLiteral432
  change ‖∑r∈Finset.univ.erase (histPrincipalAlias M hM),
    (actualOldOrdinarySpinFilterLiteral432 (s::tail) (histAliasMomentum M p r))^2*
      Complex.sin (histAliasMomentum M p r i)/
      ((M:ℂ)*(actualOldOrdinaryBandOmegaLiteral432 (histAliasMomentum M p r)+
        actualOldOrdinaryBandKLiteral432 (histAliasMomentum M p r)))‖≤_
  apply (norm_sum_le _ _).trans
  calc
    _≤∑r∈Finset.univ.erase (histPrincipalAlias M hM),
      C^2*K*(actualHistAliasWeight432 M (s.J-1) r)^2:=by
      apply Finset.sum_le_sum;intro r hr
      obtain ⟨μ,hμ⟩:=actualOldOrdinaryAliasNonprincipalAxis432 M hM r (Finset.mem_erase.mp hr).1
      have hKernel:=actualOldOrdinaryWilsonNonprincipalAliasKernel432 M hM hO p r μ i η hη hη1 hηκ hx hy hμ
      have hKernel':‖actualOldOrdinaryBandKernelLiteral432 i (histAliasMomentum M p r)‖/(M:ℝ)≤K:=by
        apply hKernel.trans
        apply (div_le_iff₀ (by positivity)).mpr
        dsimp [K] at *
        nlinarith [mul_nonneg hK (abs_nonneg (actualHistAliasRealOffset432 M r μ))]
      have hu:=actualOldOrdinarySpinFilterUniform432 s tail hA p r η hη hx hy
      change ‖actualOldOrdinarySpinFilterLiteral432 (s::tail) (histAliasMomentum M p r)‖≤
        C*actualHistAliasWeight432 M (s.J-1) r at hu
      rw [norm_div,norm_mul,norm_pow,norm_mul,Complex.norm_natCast]
      unfold actualOldOrdinaryBandKernelLiteral432 at hKernel'
      rw [norm_div] at hKernel'
      calc
        _=‖actualOldOrdinarySpinFilterLiteral432 (s::tail) (histAliasMomentum M p r)‖^2*
          (‖Complex.sin (histAliasMomentum M p r i)‖/
            ‖actualOldOrdinaryBandOmegaLiteral432 (histAliasMomentum M p r)+
              actualOldOrdinaryBandKLiteral432 (histAliasMomentum M p r)‖/(M:ℝ)):=by ring
        _≤(C*actualHistAliasWeight432 M (s.J-1) r)^2*K:=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2) hKernel' (by positivity) (by positivity)
        _=_:=by ring
    _≤∑r:HistAlias M,C^2*K*(actualHistAliasWeight432 M (s.J-1) r)^2:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _=>by positivity)
    _≤_:=by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 M (s.J-1) hm) (by positivity)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasNonprincipalAxis432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinNonprincipalUniform432
