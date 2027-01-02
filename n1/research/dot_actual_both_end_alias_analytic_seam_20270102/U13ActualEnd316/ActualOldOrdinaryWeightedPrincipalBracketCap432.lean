import ActualOldOrdinaryVariableAliasTransferBounds432
import ActualHistoryAliasWeightMass432
/-! Actual principal regular weighted bracket price: original
t_a^-1 times bounded coarse projection and absolutely summed
nonprincipal t_l² products of size O(L). No principal pole.
Uniform sqrt L as required for true inherited end alias envelope. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryWeightedPrincipalBracketCap432(L m:ℕ)(hL:0<L)(hodd:L%2=1)(hm:1≤m)
    (p:HistMomentum)(w:ℝ)(hw:0≤w)(hw1:w≤1)(hw0:4*w≤actualHistPrincipalLineLowerConst432)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)
    (E:HistAlias L→ℂ)(B0:ℂ)(C B:ℝ)(hC:0≤C)(hB:0≤B)
    (hE:∀l≠histPrincipalAlias L hL,‖E l‖≤C*(L:ℝ))
    (hB0:‖B0‖≤B):
    let t:=actualOldOrdinaryVariableAliasT432 L m p
    let a:=histPrincipalAlias L hL
    let Q:ℝ:=(Real.exp w*actualHistAliasLineConstant432 w)^(4*m)
    let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
    let c:=actualOldNativePrincipalBoxLower432 w
    ‖(t a)⁻¹*(B0-∑l∈Finset.univ.erase a,t l^2*E l)‖≤
      ((B+Q^2*C*S)/c^m)*Real.sqrt L:=by
  classical
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let a:=histPrincipalAlias L hL
  let Q:ℝ:=(Real.exp w*actualHistAliasLineConstant432 w)^(4*m)
  let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let c:=actualOldNativePrincipalBoxLower432 w
  have hc:0<c:=actualOldNativePrincipalBoxLowerPositive432 w
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hT:=actualOldOrdinaryVariableAliasTPrincipalLower432 L m hL p w hw hw1 hw0 hx hy
  change c^m/Real.sqrt L≤‖t a‖ at hT
  have ht:0<‖t a‖:=lt_of_lt_of_le (by positivity) hT
  have hinv:‖(t a)⁻¹‖≤Real.sqrt L/c^m:=by
    rw [norm_inv,←one_div]
    calc
      _≤1/(c^m/Real.sqrt L):=one_div_le_one_div_of_le (by positivity) hT
      _=_:=by field_simp [hc.ne', (Real.sqrt_pos.2 hLr).ne'] <;> ring
  have hs:‖∑l∈Finset.univ.erase a,t l^2*E l‖≤Q^2*C*S:=by
    apply (norm_sum_le _ _).trans
    calc
      _≤∑l∈Finset.univ.erase a,Q^2*C*(actualHistAliasWeight432 L m l)^2:=by
        apply Finset.sum_le_sum;intro l hl
        have hla:l≠a:=(Finset.mem_erase.mp hl).1
        have hu:=actualOldOrdinaryVariableAliasTUpper432 L m hL hodd p l w hw hx hy
        change ‖t l‖≤Q*actualHistAliasWeight432 L m l/Real.sqrt L at hu
        rw [norm_mul,norm_pow]
        calc
          _≤(Q*actualHistAliasWeight432 L m l/Real.sqrt L)^2*(C*(L:ℝ)):=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2) (hE l hla) (norm_nonneg _) (by positivity)
          _=_:=by rw [div_pow,Real.sq_sqrt hLr.le];field_simp [hLr.ne'] <;> ring
      _≤∑l:HistAlias L,Q^2*C*(actualHistAliasWeight432 L m l)^2:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _=>by positivity)
      _≤_:=by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 L m hm) (by positivity)
  change ‖(t a)⁻¹*(B0-∑l∈Finset.univ.erase a,t l^2*E l)‖≤_
  rw [norm_mul]
  calc
    _≤(Real.sqrt L/c^m)*(B+Q^2*C*S):=mul_le_mul hinv
      ((norm_sub_le _ _).trans (add_le_add hB0 hs)) (norm_nonneg _) (by positivity)
    _=_:=by ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryWeightedPrincipalBracketCap432
