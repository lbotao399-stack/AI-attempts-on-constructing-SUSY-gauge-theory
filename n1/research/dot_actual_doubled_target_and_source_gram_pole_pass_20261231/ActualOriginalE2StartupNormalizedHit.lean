import ActualOriginalE2PlaquetteDensityHit
import XuGap.ActualU03StartupGaugeDensity948
import XuGap.ActualU2GaugeMass

/-! The one struck bare plaquette mark uses the identical
original Startup scalar e^{β}w(1) at EVERY physical positive
plane. This constant is positive; the collar factor itself
may vanish. No division by a local physical gauge weight. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU03StartupGaugeDensity948
open XuGap.Measured XuGap.ActualU2GaugeMass
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def actualOldStartupConstant (β:ℝ)(p:OldPlaquetteIndex n):ℂ:=
  if p.2.1<p.2.2 then (startupScalar β:ℂ) else 1

def actualOldStartupNormFactor (β:ℝ)(p:OldPlaquetteIndex n)(U:Config n):ℂ:=
  if p.2.1<p.2.2 then
    (plaquetteWeight β (plaquette U p.1 p.2.1 p.2.2):ℂ)/(startupScalar β:ℂ)
  else 1

theorem actualOldStartupScalarPositive (β:ℝ):0<startupScalar β:=
  mul_pos (Real.exp_pos _) collar_identity_positive

theorem actualOldFactorStartup (β:ℝ)(p:OldPlaquetteIndex n)(U:Config n):
    actualOldPlaquetteFactor β p U =
      actualOldStartupConstant β p*actualOldStartupNormFactor β p U:=by
  have h:(startupScalar β:ℂ)≠0:=by exact_mod_cast (actualOldStartupScalarPositive β).ne'
  by_cases hp:p.2.1<p.2.2
  · simp only [actualOldPlaquetteFactor,actualOldStartupConstant,actualOldStartupNormFactor,if_pos hp]
    field_simp
    ring
  · simp [actualOldPlaquetteFactor,actualOldStartupConstant,actualOldStartupNormFactor,hp]

theorem actualOldFactorStartupDerivative (R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n):
    velocity R.flow (actualOldPlaquetteFactor β p) U=
      actualOldStartupConstant β p*velocity R.flow (actualOldStartupNormFactor β p) U:=by
  have hc:actualOldStartupConstant β p≠0:=by
    unfold actualOldStartupConstant
    split
    · exact_mod_cast (actualOldStartupScalarPositive β).ne'
    · exact one_ne_zero
  have he:actualOldStartupNormFactor β p =
      fun V=> (actualOldStartupConstant β p)⁻¹*actualOldPlaquetteFactor β p V:=by
    funext V
    rw [actualOldFactorStartup,←mul_assoc,inv_mul_cancel₀ hc,one_mul]
  have hd:=((actualOldPlaquetteFactorAlong R β p U).at_zero).const_mul
      (actualOldStartupConstant β p)⁻¹
  unfold velocity
  rw [he,hd.deriv,←mul_assoc,mul_inv_cancel₀ hc,one_mul]

def actualOldStartupNormDensityHit (R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n):ℂ:=
  velocity R.flow (actualOldStartupNormFactor β p) U*
    ∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,
      actualOldStartupNormFactor β q U

theorem actualOldStartupConstantProduct (β:ℝ):
    (∏p:OldPlaquetteIndex n,actualOldStartupConstant β p)=
      (startupScalar β:ℂ)^(6*n^4):=by
  simp only [Fintype.prod_prod_type,actualOldStartupConstant]
  have he: (∏i:Fin 4,∏j:Fin 4,
      if i<j then (startupScalar β:ℂ) else 1)=(startupScalar β:ℂ)^6:=by
    norm_num [Fin.prod_univ_four] <;> ring
  simp only [he,Finset.prod_const,Finset.card_univ,Site,Fintype.card_prod,Fintype.card_fin]
  rw [←pow_mul]
  congr 2
  ring

/-- One and the SAME extensive bare scalar outside every
marked source. No selected-plaquette or seed-dependent extra
normalization. -/
theorem actualOldStartupDensityHit (R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n):
    actualOldPlaquetteDensityHit R β p U=
      (startupScalar β:ℂ)^(6*n^4)*actualOldStartupNormDensityHit R β p U:=by
  unfold actualOldPlaquetteDensityHit actualOldStartupNormDensityHit
  rw [actualOldFactorStartupDerivative]
  simp_rw [actualOldFactorStartup,Finset.prod_mul_distrib]
  rw [←actualOldStartupConstantProduct (n:=n) β]
  have he:actualOldStartupConstant β p*
      ∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,actualOldStartupConstant β q=
        ∏q:OldPlaquetteIndex n,actualOldStartupConstant β q:=
    Finset.mul_prod_erase _ _ (Finset.mem_univ p)
  rw [←he]
  ring

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldStartupDensityHit
