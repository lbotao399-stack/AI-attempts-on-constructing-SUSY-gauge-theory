import XuGap.NativeSmoothBandAlias947
namespace XuGap.NativeSmoothBandRealDenom947
noncomputable section
open scoped BigOperators
open Real Finset XuGap.NativeOverlapGradientSymbol947 XuGap.NativeSmoothBandAlias947

abbrev Momentum := Fin 4→ℝ
abbrev Alias := Fin 4→ℤ

theorem wilsonZ_half_sin (q:Momentum) (i:Fin 4) :
    wilsonZ q i=2*(Real.sin (q i/2))^2 := by
  unfold wilsonZ
  have h:=Real.cos_two_mul (q i/2)
  rw [show 2*(q i/2)=q i by ring] at h
  have h2:=Real.sin_sq_add_cos_sq (q i/2)
  nlinarith

theorem wilsonT_norm_lower (q:Momentum) (hq:∀ i,|q i|≤Real.pi) :
    2*(‖q‖/Real.pi)^2≤wilsonT q := by
  have ht:(0:ℝ)≤wilsonT q:=(wilsonT_bounds q).1
  have hi (i:Fin 4) : (q i)^2≤Real.pi^2*(wilsonT q/2) := by
    have h:=half_sin_lower (q i) (hq i)
    have hs : (|q i|/Real.pi)^2≤|Real.sin (q i/2)|^2 :=
      pow_le_pow_left₀ (by positivity) h 2
    rw [div_pow,sq_abs,sq_abs] at hs
    have ht' : wilsonZ q i≤wilsonT q:=Finset.single_le_sum
      (fun i _=>sub_nonneg.mpr (Real.cos_le_one _)) (Finset.mem_univ i)
    rw [wilsonZ_half_sin] at ht'
    have hsq := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hs
    nlinarith only [hsq,mul_le_mul_of_nonneg_right ht' (sq_nonneg Real.pi)]
  have hnorm : ‖q‖≤Real.pi*Real.sqrt (wilsonT q/2) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
    exact hi i
  have h :=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at h
  rw [div_pow]
  -- direct division of the squared inequality
  have hh:‖q‖^2/Real.pi^2≤wilsonT q/2 := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by simpa [mul_comm] using h)
  linarith

def aliasArg (M:ℕ) (p:Momentum) (r:Alias) : Momentum := fun i=>(p i+2*Real.pi*(r i:ℝ))/(M:ℝ)

theorem denominator_component (q:Momentum) (hq:∀ i,|q i|≤Real.pi) (hn:‖q‖≠0) (i:Fin 4) :
    |Real.sin (q i)/(wilsonOmega q+wilsonW q)|≤Real.pi^2/(2*‖q‖) := by
  have hn':0<‖q‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  have ht:=wilsonT_norm_lower q hq
  have hd : wilsonT q≤wilsonOmega q+wilsonW q := by unfold wilsonW; linarith [wilsonOmega_ge_one q]
  have hden : 0<wilsonOmega q+wilsonW q := lt_of_lt_of_le (by positivity : 0<2*(‖q‖/Real.pi)^2) (ht.trans hd)
  have hnum: |Real.sin (q i)|≤‖q‖ := (Real.abs_sin_le_abs).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg q)).mp le_rfl i)
  rw [abs_div,abs_of_pos hden]
  have hm : ‖q‖/(wilsonOmega q+wilsonW q)≤‖q‖/(2*(‖q‖/Real.pi)^2) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (ht.trans hd)
  calc
    _≤‖q‖/(wilsonOmega q+wilsonW q):=div_le_div_of_nonneg_right hnum hden.le
    _≤_:=hm.trans_eq (by field_simp; ring)

theorem aliasArg_norm0 (M:ℕ) (hM:0<M) (p:Momentum) :
    ‖aliasArg M p 0‖=‖p‖/(M:ℝ) := by
  have he : aliasArg M p 0= (M:ℝ)⁻¹ • p := by
    funext i; simp [aliasArg,div_eq_inv_mul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  ring

theorem aliasArg_norm_nonprincipal (M:ℕ) (hM:0<M) (p:Momentum) (hp:∀ i,|p i|≤Real.pi)
    (r:Alias) (hr:r≠0) :
    Real.pi/(M:ℝ)≤‖aliasArg M p r‖ := by
  have hi : ∃ i:Fin 4,r i≠0 := by
    by_contra h
    push_neg at h
    exact hr (funext h)
  obtain ⟨i,hi⟩:=hi
  have ha:=alias_argument_lower (p i) (hp i) (r i) hi
  have h : (1:ℝ)≤|(r i:ℝ)|:=by exact_mod_cast (Int.one_le_abs hi)
  have hh : Real.pi≤|p i+2*Real.pi*(r i:ℝ)| :=
    (by simpa using (mul_le_mul_of_nonneg_left h Real.pi_pos.le).trans ha)
  have hq := (pi_norm_le_iff_of_nonneg (norm_nonneg (aliasArg M p r))).mp le_rfl i
  change |(p i+2*Real.pi*(r i:ℝ))/(M:ℝ)|≤_ at hq
  rw [abs_div,abs_of_nonneg (by positivity : 0≤(M:ℝ))] at hq
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans hq

end
end XuGap.NativeSmoothBandRealDenom947
#print axioms XuGap.NativeSmoothBandRealDenom947.wilsonZ_half_sin
#print axioms XuGap.NativeSmoothBandRealDenom947.wilsonT_norm_lower
#print axioms XuGap.NativeSmoothBandRealDenom947.denominator_component
#print axioms XuGap.NativeSmoothBandRealDenom947.aliasArg_norm0
#print axioms XuGap.NativeSmoothBandRealDenom947.aliasArg_norm_nonprincipal
