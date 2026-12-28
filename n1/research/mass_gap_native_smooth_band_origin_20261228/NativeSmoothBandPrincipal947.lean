import XuGap.NativeSmoothBandRegular947
namespace XuGap.NativeSmoothBandPrincipal947
noncomputable section
open scoped BigOperators
open Real Finset XuGap.NativeSmoothBandRegular947 XuGap.NativeSmoothBandDirichlet947
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeActualSmoothBand947 XuGap.NativeOverlapGradientSymbol947

def width (k:ℕ):ℝ:=((2*k+1:ℕ):ℝ)
theorem width_pos (k:ℕ):0<width k:=by unfold width; positivity

def principalQ (k:ℕ) (p:Momentum):Momentum := aliasArg (2*k+1) p 0
theorem principalQ_eq (k:ℕ) : principalQ k = fun p=>(width k)⁻¹•p:=by
  funext p i
  simp [principalQ,aliasArg,width,div_eq_mul_inv,mul_comm]

def principalDen (k:ℕ) (p:Momentum):ℝ :=
  (width k)^2*(wilsonOmega (principalQ k p)+wilsonW (principalQ k p))
def principalAmp (k:ℕ) (p:Momentum):ℝ :=
  (analyticBoxProduct k (principalQ k p))^8
def principalOther (k:ℕ) (p:Momentum):ℝ :=
  wilsonOmega (principalQ k p)-wilsonW (principalQ k p)
def scaledSine (k:ℕ) (p:Momentum):Momentum :=
  fun i=>width k * Real.sin (principalQ k p i)

theorem principalDen_value (k:ℕ):principalDen k 0=0:=by
  simp [principalDen,principalQ,aliasArg,wilsonOmega,wilsonW,wilsonT,wilsonZ,wilsonS2]
theorem principalAmp_value (k:ℕ):principalAmp k 0=1:=by
  simp [principalAmp,principalQ_eq,analyticBoxProduct_zero]
theorem principalOther_value (k:ℕ):principalOther k 0=2:=by
  norm_num [principalOther,principalQ,aliasArg,wilsonOmega,wilsonW,wilsonT,wilsonZ,wilsonS2]
theorem scaledSine_value (k:ℕ):scaledSine k 0=0:=by
  funext i
  simp [scaledSine,principalQ_eq]

theorem principalDen_deriv (k:ℕ) : HasFDerivAt (principalDen k) (0:Momentum→L[ℝ]ℝ) 0:=by
  let A:Momentum→L[ℝ]Momentum:=(width k)⁻¹•ContinuousLinearMap.id ℝ Momentum
  have ha:A 0=0:=map_zero _
  have hc : HasFDerivAt (fun p:Momentum=>wilsonOmega p+wilsonW p) (0:Momentum→L[ℝ]ℝ) (A 0):=by rw [ha]; exact wilsonDenom_zero
  have h:=hc.comp (0:Momentum) A.hasFDerivAt
  change HasFDerivAt ((fun p:Momentum=>wilsonOmega p+wilsonW p) ∘ A) ((0:Momentum→L[ℝ]ℝ).comp A) 0 at h
  have h2 : HasFDerivAt (fun p=>wilsonOmega (A p)+wilsonW (A p)) (0:Momentum→L[ℝ]ℝ) 0:=by simpa using h
  have h3:=h2.const_smul ((width k)^2)
  unfold principalDen
  rw [principalQ_eq]
  simpa [A,smul_eq_mul] using h3

theorem scaledSine_deriv (k:ℕ) : HasFDerivAt (scaledSine k) (ContinuousLinearMap.id ℝ Momentum) 0:=by
  apply hasFDerivAt_pi'.mpr
  intro i
  let L : Momentum→L[ℝ]ℝ := (width k)⁻¹•(ContinuousLinearMap.proj i)
  have h0:L 0=0:=map_zero _
  have hsin:HasFDerivAt (fun p:Momentum=>Real.sin (L p)) L 0:=by
    have h:=(Real.hasDerivAt_sin (L 0)).comp_hasFDerivAt (0:Momentum) L.hasFDerivAt
    simpa [h0] using h
  have hh:=hsin.const_smul (width k)
  have he : (width k)•L=(ContinuousLinearMap.proj i : Momentum→L[ℝ]ℝ):=by
    unfold L
    rw [smul_smul,mul_inv_cancel₀ (width_pos k).ne',one_smul]
  rw [he] at hh
  simpa [scaledSine,principalQ_eq,L,smul_eq_mul] using hh

theorem principalAmp_contDiff (k:ℕ) (n:ℕ∞):ContDiff ℝ n (principalAmp k):=
  ((analyticBoxProduct_contDiff k n).comp (aliasArg_contDiff (2*k+1) 0 n)).pow 8

theorem principalOther_contDiff (k:ℕ) (n:ℕ∞):ContDiff ℝ n (principalOther k):=
  ((wilsonOmega_contDiff n).sub (wilsonW_contDiff n)).comp (aliasArg_contDiff (2*k+1) 0 n)

theorem centered_denom_positive (q:Momentum) (hq:∀ i,|q i|≤Real.pi) (hn:‖q‖≠0):
    0< wilsonOmega q+wilsonW q:=by
  have hn':0<‖q‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  have ht:=wilsonT_norm_lower q hq
  have hd: wilsonT q≤wilsonOmega q+wilsonW q:=by unfold wilsonW; linarith [wilsonOmega_ge_one q]
  exact lt_of_lt_of_le (by positivity : 0<2*(‖q‖/Real.pi)^2) (ht.trans hd)

theorem principalDen_positive (k:ℕ) (p:Momentum) (hp:∀ i,|p i|≤Real.pi) (hp0:p≠0):
    0<principalDen k p := by
  have hpn:‖p‖≠0:=norm_ne_zero_iff.mpr hp0
  have hq:‖principalQ k p‖≠0:=by
    rw [principalQ_eq,norm_smul]
    exact mul_ne_zero (norm_ne_zero_iff.mpr (inv_ne_zero (width_pos k).ne')) hpn
  exact mul_pos (sq_pos_of_pos (width_pos k)) (centered_denom_positive _ (centeredAliases_arg k p hp 0 (centeredAliases_zero k)) hq)

/-- The exact positive Wilson rationalization which removes the
principal pole in the occupied smooth-band graph. -/
theorem principal_rationalize (k:ℕ) (p:Momentum) :
    ∑ i:Fin 4,(scaledSine k p i)^2=principalDen k p*principalOther k p:=by
  let q:=principalQ k p
  have hh: 0≤(wilsonW q)^2+wilsonS2 q:=add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have he : (wilsonOmega q)^2=(wilsonW q)^2+wilsonS2 q:=Real.sq_sqrt hh
  unfold scaledSine principalDen principalOther
  simp_rw [mul_pow,←Finset.mul_sum]
  change (width k)^2*wilsonS2 q=_ 
  rw [show (width k)^2*(wilsonOmega (principalQ k p)+wilsonW (principalQ k p))*
    (wilsonOmega (principalQ k p)-wilsonW (principalQ k p)) =
      (width k)^2*((wilsonOmega q)^2-(wilsonW q)^2) by ring]
  rw [he]; ring

end
end XuGap.NativeSmoothBandPrincipal947
#print axioms XuGap.NativeSmoothBandPrincipal947.width_pos
#print axioms XuGap.NativeSmoothBandPrincipal947.principalQ_eq
#print axioms XuGap.NativeSmoothBandPrincipal947.principalDen_value
#print axioms XuGap.NativeSmoothBandPrincipal947.principalAmp_value
#print axioms XuGap.NativeSmoothBandPrincipal947.principalOther_value
#print axioms XuGap.NativeSmoothBandPrincipal947.scaledSine_value
#print axioms XuGap.NativeSmoothBandPrincipal947.principalDen_deriv
#print axioms XuGap.NativeSmoothBandPrincipal947.scaledSine_deriv
#print axioms XuGap.NativeSmoothBandPrincipal947.principalAmp_contDiff
#print axioms XuGap.NativeSmoothBandPrincipal947.principalOther_contDiff
#print axioms XuGap.NativeSmoothBandPrincipal947.centered_denom_positive
#print axioms XuGap.NativeSmoothBandPrincipal947.principalDen_positive
#print axioms XuGap.NativeSmoothBandPrincipal947.principal_rationalize
