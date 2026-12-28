import XuGap.NativeSmoothBandAliasSum947
namespace XuGap.NativeSmoothBandVector947
noncomputable section
open scoped BigOperators
open Real Finset XuGap.NativeOverlapGradientSymbol947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAliasSum947

def graphTerm (M:ℕ) (p:Momentum) (r:Alias) (i:Fin 4) : ℝ :=
  (M:ℝ)⁻¹ * (boxProduct M (aliasArg M p r))^8 *
    (Real.sin (aliasArg M p r i)/(wilsonOmega (aliasArg M p r)+wilsonW (aliasArg M p r)))

def smoothGraphVector (M:ℕ) (A:Finset Alias) (p:Momentum) : Momentum :=
  fun i=>∑ r∈A,graphTerm M p r i

theorem graphTerm_principal (M:ℕ) (hM:0<M) (p:Momentum) (hp0:‖p‖≠0)
    (hq:∀ i,|aliasArg M p 0 i|≤Real.pi) (i:Fin 4) :
    |graphTerm M p 0 i|≤Real.pi^2/(2*‖p‖) := by
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  have hp':0<‖p‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
  have hq0 : ‖aliasArg M p 0‖≠0 := by
    rw [aliasArg_norm0 M hM p]; positivity
  have hden := denominator_component (aliasArg M p 0) hq hq0 i
  have hb:=boxProduct_le_one M hM (aliasArg M p 0) hq
  have hb8 : |boxProduct M (aliasArg M p 0)|^8≤1:=by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hb 8
  unfold graphTerm
  rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hM'.le),abs_pow]
  calc
    _≤(M:ℝ)⁻¹*1*(Real.pi^2/(2*‖aliasArg M p 0‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb8 (inv_nonneg.mpr hM'.le)) hden (abs_nonneg _) (by positivity)
    _=_:=by rw [aliasArg_norm0 M hM p]; field_simp

theorem graphTerm_nonprincipal (M:ℕ) (hM:0<M) (p:Momentum) (hp:∀ i,|p i|≤Real.pi)
    (r:Alias) (hr:r≠0) (hq:∀ i,|aliasArg M p r i|≤Real.pi) (i:Fin 4) :
    |graphTerm M p r i|≤128*Real.pi*aliasWeight r := by
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  have hs:=aliasArg_norm_nonprincipal M hM p hp r hr
  have hq0:‖aliasArg M p r‖≠0 := (lt_of_lt_of_le (by positivity : 0<Real.pi/(M:ℝ)) hs).ne'
  have hden := denominator_component (aliasArg M p r) hq hq0 i
  have h1 : Real.pi^2/(2*‖aliasArg M p r‖)≤Real.pi^2/(2*(Real.pi/(M:ℝ))) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hb:=boxProduct_alias_bound M hM p hp r hq
  have hbabs : |boxProduct M (aliasArg M p r)|^8≤256*aliasWeight r := by
    rw [←abs_pow,abs_of_nonneg (by positivity : 0≤(boxProduct M (aliasArg M p r))^8)]
    exact hb
  have hweight : 0≤aliasWeight r:=Finset.prod_nonneg (fun i _=>axisWeight_nonneg _)
  unfold graphTerm
  rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hM'.le),abs_pow]
  calc
    _≤(M:ℝ)⁻¹*(256*aliasWeight r)*(Real.pi^2/(2*(Real.pi/(M:ℝ)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbabs (inv_nonneg.mpr hM'.le)) (hden.trans h1) (abs_nonneg _) (by positivity)
    _=_:=by field_simp; ring

/-- Uniform real conical estimate for the literal smooth 4-convolution
column Mθ=1 in Bands (1)-(2). The actual centered alias set is a
finite subset containing the principal alias, and every alias obeys
the original centered q bound; no M-dependent constant is allowed. -/
theorem smoothGraphVector_uniform (M:ℕ) (hM:0<M) (A:Finset Alias) (h0:0∈A)
    (p:Momentum) (hp:∀ i,|p i|≤Real.pi) (hp0:‖p‖≠0)
    (hA:∀ r∈A,∀ i,|aliasArg M p r i|≤Real.pi) (i:Fin 4) :
    |smoothGraphVector M A p i|≤(Real.pi^2/2+128*Real.pi^2*axisSum^4)/‖p‖ := by
  classical
  have hp':0<‖p‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
  have hnorm : ‖p‖≤Real.pi := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun i=>hp i)
  have hprincipal := graphTerm_principal M hM p hp0 (hA 0 h0) i
  have hother : ∑ r∈A.erase 0,|graphTerm M p r i|≤128*Real.pi*axisSum^4 := by
    calc
      _≤∑ r∈A.erase 0,128*Real.pi*aliasWeight r := Finset.sum_le_sum (fun r hr=>
        graphTerm_nonprincipal M hM p hp r (Finset.ne_of_mem_erase hr) (hA r (Finset.mem_of_mem_erase hr)) i)
      _≤_:=by rw [←Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (aliasWeight_sum_bound _) (by positivity)
  unfold smoothGraphVector
  rw [←Finset.sum_erase_add _ _ h0]
  have h := abs_add_le (∑ r∈A.erase 0,graphTerm M p r i) (graphTerm M p 0 i)
  calc
    _≤|∑ r∈A.erase 0,graphTerm M p r i|+|graphTerm M p 0 i|:=h
    _≤(∑ r∈A.erase 0,|graphTerm M p r i|)+Real.pi^2/(2*‖p‖):=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) hprincipal
    _≤128*Real.pi*axisSum^4+Real.pi^2/(2*‖p‖):=add_le_add_right hother _
    _≤_:=by
      apply (le_div_iff₀ hp').mpr
      have hh:=mul_le_mul_of_nonneg_left hnorm (by positivity : 0≤128*Real.pi*axisSum^4)
      rw [add_mul,show Real.pi^2/(2*‖p‖)*‖p‖=Real.pi^2/2 by field_simp [hp0]; ring]
      nlinarith only [hh]

end
end XuGap.NativeSmoothBandVector947
#print axioms XuGap.NativeSmoothBandVector947.graphTerm_principal
#print axioms XuGap.NativeSmoothBandVector947.graphTerm_nonprincipal
#print axioms XuGap.NativeSmoothBandVector947.smoothGraphVector_uniform
